import { describe, expect, test } from 'vitest'
import { assert_parse_constraint } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import {
  buildLPSPartition,
  generateReducedStratifiedSMTLIB,
  generateStratifiedSMTLIB,
  lpsModelToPopperModel,
  solveLPS,
} from './lps_solver'
import { evaluateWithPopperModelExact } from './popper'
import { init_z3, WrappedSolver } from './z3_integration'

describe('PopperSAT LPS structural reductions and tactic portfolio', () => {
  test('coarsest distinguishing partition merges indistinguishable states and lifts across layers', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const inputs = [
      'Pr(A & B | true) = 0',
      'Pr(C & D | A & B) = 1/3',
      'Pr(A & B | C & D) = 1/2',
    ]
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new TruthTable(variables_in_constraints(constraints))
    expect(tt.n_states()).toBe(16)

    const partition = buildLPSPartition(tt, constraints)
    expect(partition.buckets.length).toBeLessThan(16)

    const res = await solveLPS(solver, tt, constraints, undefined, undefined, 15_000)
    expect(res.status).toBe('sat')
    if (res.status !== 'sat') return
    const popper = lpsModelToPopperModel(tt, res.model)
    for (const c of constraints) {
      expect(evaluateWithPopperModelExact(tt, popper, { tag: 'constraint', constraint: c })).toBe(true)
    }
    // Every original state has a value at every layer.
    for (let k = 1; k <= res.model.numLayers; k++) {
      expect(res.model.layerValues.get(k)?.size).toBe(16)
    }
  })

  test('unconditional linear problems run directly in QF_LRA with pure linear aliases', () => {
    const inputs = ['Pr(A | true) = 1/3', 'Pr(B | true) = 1/2', 'Pr(A & B | true) >= 1/6']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new TruthTable(variables_in_constraints(constraints))
    const partition = buildLPSPartition(tt, constraints)
    const encoded = generateReducedStratifiedSMTLIB(tt, constraints, 1, partition)
    expect(encoded.isLinear).toBe(true)
    expect(encoded.smtlib).toContain('(set-logic QF_LRA)')
    expect(encoded.smtlib).not.toContain('(=>')
  })

  test('duplicate Pr(phi | psi) occurrences share one probability variable', () => {
    const inputs = ['Pr(A | B) + Pr(A | B) = 1', 'Pr(A | B) > 0']
    const constraints = inputs.map(assert_parse_constraint)
    const tt = new TruthTable(variables_in_constraints(constraints))
    const partition = buildLPSPartition(tt, constraints)
    const encoded = generateReducedStratifiedSMTLIB(tt, constraints, 2, partition)
    expect(encoded.smtlib).toContain('(declare-const _p0 Real)')
    expect(encoded.smtlib).not.toContain('(declare-const _p1 Real)')
  })

  test('soundness cross-check against unreduced stratified LPS encoding', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const suite: string[][] = [
      ['Pr(A | true) = 0', 'Pr(B | A) = 1/2', 'Pr(~B | A) = 1/2'],
      ['Pr(B | true) = 0', 'Pr(A | B) = 0', 'Pr(C | A & B) = 1/2'],
      ['Pr(A | B) = 1', 'Pr(B | A) = 1', 'Pr(A | true) = 0', 'Pr(B | true) = 0'],
      ['Pr(A | B) > 1/2', 'Pr(B | C) > 1/2', 'Pr(A | C) < 1/4', 'Pr(C | true) = 0'],
      ['Pr(A | B) = 1/2', 'Pr(B | A) = 1/3', 'Pr(A | true) = 1/4'],
      ['Pr(A | A & ~A) != 1'],
      ['Pr(A | A) != 1'],
      ['Pr(A | B) = Pr(A | ~B)', 'Pr(A | B) = 1/3', 'Pr(B | true) = 0'],
      ['Pr(A | true) * Pr(B | A) != Pr(A & B | true)'],
      ['Pr(A | true)^2 = 1/2', 'Pr(B | A) = 1/3'],
    ]

    for (const inputs of suite) {
      const constraints = inputs.map(assert_parse_constraint)
      const tt = new TruthTable(variables_in_constraints(constraints))
      const opt = await solveLPS(solver, tt, constraints, undefined, undefined, 15_000)

      // Compare against unreduced stratified baseline at the same layer bound (or max layers).
      const maxK = opt.status === 'sat' ? opt.model.numLayers : 3
      const baseRes = await solver.solve(generateStratifiedSMTLIB(tt, constraints, maxK), undefined, undefined, 10_000)
      if (baseRes.status === 'sat' || baseRes.status === 'unsat') {
        expect(opt.status, inputs.join('; ')).toBe(baseRes.status)
      }
      if (opt.status === 'sat') {
        const popper = lpsModelToPopperModel(tt, opt.model)
        for (const c of constraints) {
          expect(evaluateWithPopperModelExact(tt, popper, { tag: 'constraint', constraint: c }), `model check: ${inputs.join('; ')}`).toBe(true)
        }
      }
    }
  }, 120_000)
})
