import { describe, expect, test } from 'vitest'
import { assert_parse_constraint, parse_constraint_or_real_expr } from './parser'
import { TruthTable, variables_in_constraints } from './pr_sat'
import { exactToString, init_z3, model_assignment_output_to_string, pr_sat_wrapped, WrappedSolver } from './z3_integration'
import { CHECK_TIME_LIMIT_MS, generateStratifiedSMTLIB, lpsModelToPopperModel, solveLPS } from './lps_solver'
import { evaluateWithPopperModelExact, hasUndefinedTerm, isDivisionByZero } from './popper'
import { ConstraintOrRealExpr } from './types'
import { assert_result, sleep } from './utils'

// These tests exercise `solveLPS` and `WrappedSolver`, the solve path the
// browser app uses.

const solve = async (solver: WrappedSolver, inputs: string[], timeout_ms: number = 20_000) => {
  const constraints = inputs.map((input) => assert_parse_constraint(input))
  const tt = new TruthTable(variables_in_constraints(constraints))
  const result = await solveLPS(solver, tt, constraints, undefined, undefined, timeout_ms)
  return { tt, constraints, result }
}

const parse = (input: string): ConstraintOrRealExpr => assert_result(parse_constraint_or_real_expr(input))

// A problem Z3 cannot decide within a few seconds.
const HARD = [
  'Pr(X & Y | true) = Pr(X | true) * Pr(Y | true)', 'Pr(X & Z | true) = Pr(X | true) * Pr(Z | true)', 'Pr(Y & Z | true) = Pr(Y | true) * Pr(Z | true)',
  'Pr(X & U | true) = Pr(X | true) * Pr(U | true)', 'Pr(Y & U | true) = Pr(Y | true) * Pr(U | true)', 'Pr(Z & U | true) = Pr(Z | true) * Pr(U | true)',
  'Pr(X & Y & Z | true) = Pr(X | true) * Pr(Y | true) * Pr(Z | true)', 'Pr(X & Y & U | true) = Pr(X | true) * Pr(Y | true) * Pr(U | true)',
  'Pr(X & Z & U | true) = Pr(X | true) * Pr(Z | true) * Pr(U | true)', 'Pr(Y & Z & U | true) = Pr(Y | true) * Pr(Z | true) * Pr(U | true)',
  'Pr(X & Y & Z & U | true) ≠ Pr(X | true) * Pr(Y | true) * Pr(Z | true) * Pr(U | true)',
]

describe('solveLPS with WrappedSolver', () => {
  test('repeated solves share one Z3 context and do not exhaust memory', async () => {
    const z3 = await init_z3()
    let contexts = 0
    const counting = { ...z3, Context: ((name: string) => { contexts++; return z3.Context(name) }) as typeof z3.Context }
    const solver = new WrappedSolver(counting, async () => counting)
    // A context per Z3 check used to abort Z3 with an out-of-memory error
    // after roughly 180 checks. The second problem needs three layers, so
    // each of its solves makes three checks.
    for (let i = 0; i < 400; i++) {
      expect((await solve(solver, ['Pr(A | true) = 1/2'])).result.status).toBe('sat')
      if (i % 4 === 0) {
        expect((await solve(solver, ['Pr(B | true) = 0', 'Pr(A | B) = 0', 'Pr(C | A & B) = 1/2'])).result.status).toBe('sat')
      }
    }
    expect(contexts).toBe(1)
  }, 300_000)

  test('values of real variables are part of the model and exact', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { result } = await solve(solver, [
      'x = 9007199254740993 & y^2 = 2 & y > 0',
      'z = -1/2',
      'w = 12345678901234567891/100000000000000000000',
      'u^2 = 12345678901234567891 & u < 0',
      'c^3 = 2',
    ])
    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return
    const exact = (name: string) => exactToString(assert_exists_in(result.model.realVarValues, name))
    const shown = (name: string) => model_assignment_output_to_string(assert_exists_in(result.model.realVarAssignments, name))

    expect(exact('x')).toEqual('9007199254740993')
    expect(shown('x')).toEqual('9007199254740993')
    expect(exact('y')).toEqual('√2')
    expect(result.model.realVarAssignments.get('y')).toEqual({ tag: 'generic-root-obj', degree: 2, coefficients: [1, 0, -2], index: 2 })
    // A negative rational used to be read as 0.
    expect(exact('z')).toEqual('-1/2')
    // Large numerators and denominators used to be rounded through doubles.
    expect(exact('w')).toEqual('12345678901234567891/100000000000000000000')
    expect(shown('w')).toEqual('12345678901234567891 / 100000000000000000000')
    expect(exact('u')).toEqual('-√12345678901234567891')
    // A cubic irrational has no exact ExactNumber: a decimal for arithmetic,
    // and Z3's exact root for display.
    expect(result.model.realVarValues.get('c')).toEqual({ tag: 'float', value: Math.cbrt(2) })
    expect(result.model.realVarAssignments.get('c')).toEqual({ tag: 'generic-root-obj', degree: 3, coefficients: [1, 0, 0, -2], index: 1 })
  })

  test('SMT-LIB builtin names are usable as variable names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, constraints, result } = await solve(solver, ['and = 2 & true = 1 & or > and'])
    expect(result.status).toBe('sat')
    expect(generateStratifiedSMTLIB(tt, constraints, 1)).toContain('(declare-const v_and Real)')
    if (result.status !== 'sat') return
    expect(exactToString(assert_exists_in(result.model.realVarValues, 'and'))).toEqual('2')
    expect(exactToString(assert_exists_in(result.model.realVarValues, 'true'))).toEqual('1')
  })

  test('a variable Z3 leaves unassigned can still be evaluated', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, result } = await solve(solver, ['Pr(A | true) = 1/2', '0*x = 0'])
    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return
    const model = lpsModelToPopperModel(tt, result.model)
    expect(result.model.realVarAssignments.get('x')).toBeDefined()
    expect(evaluateWithPopperModelExact(tt, model, parse('x'))).toEqual({ tag: 'rational', value: { numer: 0n, denom: 1n } })
    expect(evaluateWithPopperModelExact(tt, model, parse('0*x = 0'))).toBe(true)
  })

  test('constraint evaluation flags an undefined term and follows the solver', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const { tt, result } = await solve(solver, ['x = 0', 'Pr(B | true) = 0', 'Pr(A | true) = 1/2'])
    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return
    const model = lpsModelToPopperModel(tt, result.model)
    const evaluate = (input: string) => [evaluateWithPopperModelExact(tt, model, parse(input)), hasUndefinedTerm(tt, model, parse(input))]

    // A comparison with a zero denominator is false, so its negation is true.
    expect(evaluate('1/x = 0')).toEqual([false, true])
    expect(evaluate('1/x != 0')).toEqual([false, true])
    expect(evaluate('~(1/x = 0)')).toEqual([true, true])
    expect(evaluate('x^-1 > 0')).toEqual([false, true])
    // The flag does not depend on the order of the disjuncts.
    expect(evaluate('(1 = 1) \\/ (1/x = 2)')).toEqual([true, true])
    expect(evaluate('(1/x = 2) \\/ (1 = 1)')).toEqual([true, true])
    expect(evaluate('Pr(A | true) = 1/2')).toEqual([true, false])
    // Conditioning on an abnormal event is defined in Popper's theory: the value is 1.
    expect(evaluate('Pr(A | B) = 1')).toEqual([true, false])
    // A real expression with an undefined term has no value.
    expect(() => evaluateWithPopperModelExact(tt, model, parse('1/x'))).toThrow()
    try {
      evaluateWithPopperModelExact(tt, model, parse('Pr(A | true) / x'))
    } catch (error) {
      expect(isDivisionByZero(error)).toBe(true)
    }
  })

  test('the evaluator agrees with the solver about undefined terms', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const base = await solve(solver, ['x = 0'])
    expect(base.result.status).toBe('sat')
    if (base.result.status !== 'sat') return
    const model = lpsModelToPopperModel(base.tt, base.result.model)
    // With x fixed at 0 each constraint below has one truth value, so adding
    // it to `x = 0` is satisfiable exactly when it evaluates to true.
    for (const input of [
      '1/x = 2', '1/x != 2', '~(1/x = 2)', '~(1/x != 2)', '~~(1/x = 2)',
      '(1/x = 2) \\/ (1 = 1)', '(1 = 1) \\/ (1/x = 2)', '(1/x = 2) & (1 = 1)',
      '(1/x = 2) -> (1 = 2)', '(1 = 1) -> (1/x = 2)',
      '(1/x = 2) <-> (1 = 2)', '(1/x = 2) <-> (1 = 1)', '(1/x = 2) <-> (x^-2 = 1)',
      '0 * (1/x) = 0', '(1/x)^0 = 1', 'x^0 = 1', '2^-1 = 1/2', '1/(1/x) = 0',
    ]) {
      const evaluated = evaluateWithPopperModelExact(base.tt, model, parse(input))
      const solved = await solve(solver, ['x = 0', input])
      expect([input, solved.result.status]).toEqual([input, evaluated ? 'sat' : 'unsat'])
    }
  })

  test('hitting a time limit reports unknown and says which limit', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)

    // The caller's timeout is the shorter limit here.
    const start = performance.now()
    const short = await solve(solver, HARD, 600)
    expect(short.result).toEqual({ status: 'unknown', reason: 'timeout', time_limit: { scope: 'total' } })
    expect(performance.now() - start).toBeGreaterThanOrEqual(500)

    // With time to spare, the limit on a single check stops the search.
    const long = await solve(solver, HARD, 30_000)
    expect(long.result).toEqual({ status: 'unknown', reason: 'timeout', time_limit: { scope: 'check', limit_ms: CHECK_TIME_LIMIT_MS, layers: 1 } })

    // The shared context must be fully usable after a timeout.
    for (let i = 0; i < 3; i++) {
      expect((await solve(solver, ['Pr(A | true) = 1/2', 'Pr(B | A) = 1/3'])).result.status).toBe('sat')
      expect((await solve(solver, ['Pr(A | true) > 1'])).result.status).toBe('unsat')
    }
  }, 120_000)
})

// `pr_sat_wrapped` is the Kolmogorov solve path inherited from PrSAT. The app
// does not use it, but it shares `WrappedSolver` and the SMT-LIB translation.
describe('pr_sat_wrapped (inherited PrSAT path)', () => {
  test('reports the values of real variables, exactly, under prefixed names', async () => {
    const z3 = await init_z3()
    const solver = new WrappedSolver(z3, async () => z3)
    const constraints = ['x = 9007199254740993 & y^2 = 2 & y > 0', 'and = 2 & or > and', '0*z = 0'].map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await pr_sat_wrapped(solver, tt, constraints)
    expect(result.smtlib_input).toContain('(declare-const v_and Real)')
    const output = result.solver_output
    expect(output.status).toBe('sat')
    if (output.status !== 'sat') return
    expect(model_assignment_output_to_string(output.variable_assignments['x'])).toEqual('9007199254740993')
    expect(output.variable_assignments['y']).toEqual({ tag: 'generic-root-obj', degree: 2, coefficients: [1, 0, -2], index: 2 })
    expect(model_assignment_output_to_string(output.variable_assignments['and'])).toEqual('2')
    // Z3 leaves z unassigned; model completion still gives it a value.
    expect(output.variable_assignments['z']).toEqual({ tag: 'literal', value: 0 })
    expect((await output.evaluate(tt, parse('z + 1'))).tag).toBe('result')
  })
})

const assert_exists_in = <V>(map: Map<string, V>, key: string): V => {
  const value = map.get(key)
  if (value === undefined) throw new Error(`No entry for '${key}'`)
  return value
}

describe('WrappedSolver cancellation', () => {
  // A stand-in for a Z3 instance: `check` either never finishes or finishes
  // when interrupted, and thread termination is recorded.
  const fake_z3 = (check_finishes_on_interrupt: boolean) => {
    const calls = { terminated: 0, contexts: 0 }
    let interrupt: (() => void) | undefined
    const z3: any = {
      em: { PThread: { terminateAllThreads: () => { calls.terminated++ } } },
      Context: () => {
        calls.contexts++
        return {
          Solver: class {
            set() {}
            fromString() {}
            release() {}
            check() {
              return check_finishes_on_interrupt
                ? new Promise((resolve) => { interrupt = () => resolve('unknown') })
                : new Promise(() => {})
            }
            reasonUnknown() { return 'canceled' }
          },
          interrupt: () => interrupt?.(),
        }
      },
    }
    return { z3, calls }
  }

  test('a Z3 abort loads a fresh instance so later solves can work', async () => {
    const dead: any = {
      em: { PThread: { terminateAllThreads: () => {} } },
      Context: () => ({
        Solver: class {
          set() {}
          fromString() {}
          release() {}
          check() { return Promise.reject(new Error('Aborted(Cannot enlarge memory arrays (OOM))')) }
        },
        interrupt: () => {},
      }),
    }
    let inits = 0
    const fresh = fake_z3(true)
    const solver = new WrappedSolver(dead, async () => { inits++; return fresh.z3 })
    const result = await solver.solve('', undefined, undefined, 1000)
    expect(result.status).toBe('exception')
    await sleep(20)
    expect(inits).toBe(1)
    // The next solve runs on the fresh instance, in a new context.
    const ac = new AbortController()
    const next = solver.solve('', ac.signal, undefined, 1000)
    setTimeout(() => ac.abort(), 10)
    expect(await next).toEqual({ status: 'cancelled' })
    expect(fresh.calls.contexts).toBe(1)
  })

  test('a clean cancel loads one fresh instance and stops the old one', async () => {
    const old = fake_z3(true)
    let inits = 0
    const solver = new WrappedSolver(old.z3, async () => { inits++; await sleep(20); return fake_z3(true).z3 })
    const ac = new AbortController()
    const result = solver.solve('', ac.signal, undefined, 1000)
    setTimeout(() => ac.abort(), 10)
    expect(await result).toEqual({ status: 'cancelled' })
    expect(inits).toBe(1)
    expect(old.calls.terminated).toBe(1)
  })

  test('a slow cancel still loads only one fresh instance', async () => {
    const old = fake_z3(false)
    let inits = 0
    const solver = new WrappedSolver(old.z3, async () => { inits++; await sleep(20); return fake_z3(false).z3 })
    const ac = new AbortController()
    const result = solver.solve('', ac.signal, async () => undefined, 1000)
    setTimeout(() => ac.abort(), 10)
    expect(await result).toEqual({ status: 'cancelled' })
    await sleep(100)
    expect(inits).toBe(1)
    expect(old.calls.terminated).toBe(1)
  }, 20_000)

  test('a cancelled LPS search stops and reports the cancellation', async () => {
    const z3 = await init_z3()
    let inits = 0
    const solver = new WrappedSolver(z3, async () => { inits++; return await init_z3() })
    const constraints = HARD.map((input) => assert_parse_constraint(input))
    const tt = new TruthTable(variables_in_constraints(constraints))
    const ac = new AbortController()
    setTimeout(() => ac.abort(), 100)
    expect(await solveLPS(solver, tt, constraints, undefined, ac.signal, 30_000)).toEqual({ status: 'error', message: 'Cancelled' })
    expect(inits).toBe(1)
    // The fresh instance works.
    expect((await solve(solver, ['Pr(A | true) = 1/2'])).result.status).toBe('sat')
  }, 60_000)
})
