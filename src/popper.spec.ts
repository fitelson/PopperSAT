/**
 * Tests for Popper-specific semantics and the LPS solver.
 *
 * Key Popper semantics:
 * - P(φ | ⊥) = 1 for all φ (conditioning on contradiction always gives 1)
 * - P(φ | ψ) = 1 when ψ is abnormal (zero mass at all layers)
 * - P(φ | ψ) follows standard conditional probability when ψ is normal
 */
import { describe, expect, test, beforeAll } from 'vitest'
import { constraint_builder, real_expr_builder, sentence_builder, TruthTable, variables_in_constraints } from './pr_sat'
import { EXACT_ZERO, init_z3, WrappedSolver } from './z3_integration'
import { solveLPS, lpsModelToPopperModel, generateStratifiedSMTLIB } from './lps_solver'
import { assert_parse_constraint } from './parser'
import {
  createStubPopperModel,
  sentenceToProposition,
  evaluateRealExpr,
  evaluateConstraint,
  evaluateWithPopperModelExact,
  hasUndefinedTerm,
  isDivisionByZero,
  PopperModel,
  entails,
  mutuallyExclusive,
  conjoin
} from './popper'
import { PrSat } from './types'

type Sentence = PrSat['Sentence']
type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']

const { eq, gt, cnot, cor, cimp, ciff } = constraint_builder
const { cpr, lit, multiply, plus, divide, power, vbl, neg } = real_expr_builder
const { and, or, not, letter, val } = sentence_builder

// Helper: unconditional probability in Popper's system is Pr(A | ⊤)
const pr = (s: Sentence): RealExpr => cpr(s, val(true))

const [A, B, C] = [letter('A'), letter('B'), letter('C')]

let solver: WrappedSolver

beforeAll(async () => {
  const z3_interface = await init_z3()
  const reinit = async () => {
    const z3 = await init_z3()
    return z3
  }
  solver = new WrappedSolver(z3_interface, reinit)
})

// Helper to create TruthTable from letter sentences
const makeTT = (letters: Sentence[]): TruthTable => {
  // Extract letter ids from sentences
  const letterIds = letters.map(l => {
    if (l.tag !== 'letter') throw new Error('Expected letter')
    return l as PrSat['Sentence'] & { tag: 'letter' }
  })
  return new TruthTable({ real: [], sentence: letterIds })
}

describe('Popper utilities', () => {
  describe('sentenceToProposition', () => {
    test('⊤ is all states', () => {
      const tt = makeTT([A])
      const prop = sentenceToProposition(tt, val(true))
      expect(prop.size).toBe(2)  // 2^1 = 2 states
      expect(prop.has(0)).toBe(true)
      expect(prop.has(1)).toBe(true)
    })

    test('⊥ is empty set', () => {
      const tt = makeTT([A])
      const prop = sentenceToProposition(tt, val(false))
      expect(prop.size).toBe(0)
    })

    test('A is half the states', () => {
      const tt = makeTT([A, B])
      const prop = sentenceToProposition(tt, A)
      expect(prop.size).toBe(2)  // 2 of 4 states
    })

    test('A ∧ B is one state (for 2 variables)', () => {
      const tt = makeTT([A, B])
      const prop = sentenceToProposition(tt, and(A, B))
      expect(prop.size).toBe(1)
    })
  })

  describe('proposition operations', () => {
    test('entails: A ∧ B entails A', () => {
      const tt = makeTT([A, B])
      const propAB = sentenceToProposition(tt, and(A, B))
      const propA = sentenceToProposition(tt, A)
      expect(entails(propAB, propA)).toBe(true)
    })

    test('entails: A does not entail A ∧ B', () => {
      const tt = makeTT([A, B])
      const propAB = sentenceToProposition(tt, and(A, B))
      const propA = sentenceToProposition(tt, A)
      expect(entails(propA, propAB)).toBe(false)
    })

    test('mutuallyExclusive: A and ¬A', () => {
      const tt = makeTT([A])
      const propA = sentenceToProposition(tt, A)
      const propNotA = sentenceToProposition(tt, not(A))
      expect(mutuallyExclusive(propA, propNotA)).toBe(true)
    })

    test('conjoin: A ∧ B', () => {
      const tt = makeTT([A, B])
      const propA = sentenceToProposition(tt, A)
      const propB = sentenceToProposition(tt, B)
      const propAB = conjoin(propA, propB)
      const expectedAB = sentenceToProposition(tt, and(A, B))
      expect(propAB).toEqual(expectedAB)
    })
  })
})

describe('LPS Solver', () => {
  test('simple SAT', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0))  // Pr(A | ⊤) > 0
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
  }, 30000)

  test('simple UNSAT', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(1))  // Pr(A | ⊤) > 1 is impossible
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('unsat')
  }, 30000)

  test('conditional probability basic', async () => {
    const constraints: Constraint[] = [
      eq(cpr(A, B), lit(0.5))  // Pr(A | B) = 0.5
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
  }, 30000)

  test('Dorst-style conditional constraints do not hang search', async () => {
    const [P, Q, C] = [letter('P'), letter('Q'), letter('C')]
    const constraints: Constraint[] = [
      eq(cpr(C, val(true)), cpr(Q, P)),
      eq(cpr(C, not(Q)), cpr(Q, and(P, not(Q)))),
      eq(cpr(C, or(not(P), Q)), cpr(Q, and(P, or(not(P), Q)))),
      gt(cpr(and(P, not(Q)), val(true)), lit(0)),
      constraint_builder.lt(cpr(and(P, sentence_builder.iff(Q, C)), val(true)), lit(1)),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const started = Date.now()
    const result = await solveLPS(solver, tt, constraints, undefined, undefined, 3_000)

    expect(Date.now() - started).toBeLessThan(5_000)
    expect(['sat', 'unsat', 'unknown']).toContain(result.status)
  }, 10000)

  test('cyclic disjunctive conditional constraints do not hang search', async () => {
    const constraints: Constraint[] = [
      eq(cpr(A, or(A, B)), cpr(B, or(A, B))),
      eq(cpr(B, or(B, C)), cpr(C, or(B, C))),
      constraint_builder.neq(cpr(A, or(A, C)), cpr(C, or(A, C))),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const started = Date.now()
    const result = await solveLPS(solver, tt, constraints, undefined, undefined, 3_000)

    expect(Date.now() - started).toBeLessThan(5_000)
    expect(result.status).toBe('unsat')
  }, 10000)

  test('conditional chain-rule disequality is unsat without hanging search', async () => {
    const D = letter('D')
    const constraints: Constraint[] = [
      constraint_builder.neq(
        cpr(and(A, and(B, C)), D),
        multiply(
          multiply(cpr(C, and(A, and(B, D))), cpr(B, and(A, D))),
          cpr(A, D)
        )
      ),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const started = Date.now()
    const result = await solveLPS(solver, tt, constraints, undefined, undefined, 3_000)

    expect(Date.now() - started).toBeLessThan(1_000)
    expect(result.status).toBe('unsat')
  }, 10000)

  test('Bayes theorem holds', async () => {
    // Pr(A|B) * Pr(B) = Pr(B|A) * Pr(A)
    const constraints: Constraint[] = [
      cnot(eq(
        multiply(cpr(A, B), pr(B)),
        multiply(cpr(B, A), pr(A))
      ))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    // Should be UNSAT because Bayes' theorem is a logical truth
    expect(result.status).toBe('unsat')
  }, 30000)

  test('adaptive layer bound finds models needing three layers', async () => {
    const constraints: Constraint[] = [
      eq(cpr(B, val(true)), lit(0)),
      eq(cpr(A, B), lit(0)),
      eq(cpr(C, and(A, B)), lit(0.5)),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))

    const twoLayerResult = await solveLPS(solver, tt, constraints, 2)
    expect(twoLayerResult.status).toBe('unsat')

    const threeLayerResult = await solveLPS(solver, tt, constraints, 3)
    expect(threeLayerResult.status).toBe('sat')

    const adaptiveResult = await solveLPS(solver, tt, constraints)
    expect(adaptiveResult.status).toBe('sat')
  }, 30000)

  test('constraint-level conditionals and biconditionals solve', async () => {
    const constraints: Constraint[] = [
      cimp(eq(pr(A), lit(0)), eq(pr(A), lit(0))),
      ciff(eq(pr(B), lit(1)), eq(pr(B), lit(1))),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
  }, 30000)

  test('extracts conditioning events inside constraint-level conditionals', async () => {
    const constraints: Constraint[] = [
      cimp(eq(cpr(A, B), lit(1)), eq(lit(0), lit(1))),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
  }, 30000)

  test('declares free real variables', async () => {
    const constraints: Constraint[] = [
      eq(vbl('x'), lit(0.5))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const popperModel = lpsModelToPopperModel(tt, result.model)
    expect(evaluateRealExpr(tt, popperModel, vbl('x'))).toBe(0.5)
  }, 30000)

  test('guards explicit division by zero', async () => {
    const constraints: Constraint[] = [
      eq(divide(lit(1), lit(0)), lit(0))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('unsat')
  }, 30000)

  test('does not hoist division guards out of disjunctions', async () => {
    const constraints: Constraint[] = [
      eq(vbl('x'), lit(0)),
      cor(eq(lit(1), lit(1)), eq(divide(lit(1), vbl('x')), lit(2))),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
  }, 30000)

  test('does not hoist negative-power guards out of implications', async () => {
    const constraints: Constraint[] = [
      eq(vbl('x'), lit(0)),
      cimp(eq(lit(0), lit(1)), eq(power(vbl('x'), neg(lit(1))), lit(2))),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
  }, 30000)

  test('expands integer powers', async () => {
    const constraints: Constraint[] = [
      eq(power(lit(2), lit(3)), lit(8))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)

    expect(result.status).toBe('sat')
  }, 30000)

  test('preserves exact large integer literals through the solver', async () => {
    const constraints = [
      assert_parse_constraint('x = 9007199254740993'),
      assert_parse_constraint('x != 9007199254740992'),
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    expect((await solveLPS(solver, tt, constraints)).status).toBe('sat')
  }, 30000)

  test('reports solver exceptions instead of converting them to UNSAT', async () => {
    const constraints = [eq(vbl('x'), lit(1))]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const failingSolver = {
      solve: async () => ({ status: 'exception' as const, message: 'synthetic solver failure' })
    } as unknown as WrappedSolver
    expect(await solveLPS(failingSolver, tt, constraints)).toEqual({
      status: 'error', message: 'synthetic solver failure'
    })
  })

  test('a chain of biconditionals does not double in size per link', () => {
    // Each side of a biconditional is translated once, guards included.
    const atom = eq(divide(lit(1), vbl('x')), lit(2))
    const chain = (n: number): Constraint => n === 1 ? atom : ciff(atom, chain(n - 1))
    const size = (n: number): number => {
      const constraints = [chain(n)]
      return generateStratifiedSMTLIB(new TruthTable(variables_in_constraints(constraints)), constraints, 2).length
    }
    expect(size(30)).toBeLessThan(4 * size(10))
  })

  test('rejects nested powers that would expand without bound', async () => {
    const tower = power(power(vbl('x'), lit(1024)), lit(1024))
    const constraints = [eq(tower, lit(1))]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)
    expect(result.status).toBe('error')
    if (result.status === 'error') expect(result.message).toContain('Nested exponents multiply')
  })

  test('rejects exponent magnitudes that could exhaust the browser', async () => {
    const constraints = [eq(power(lit(2), lit(1025)), lit(1))]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints)
    expect(result.status).toBe('error')
    if (result.status === 'error') expect(result.message).toContain('at most 1024')
  })
})

describe('Popper model evaluation', () => {
  test('P(⊤ | ⊤) = 1', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0))  // Just need some constraint to get a model
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)

    // P(⊤ | ⊤) = 1
    const top = sentenceToProposition(tt, val(true))
    expect(model.conditionalProbability(top, top)).toBe(1)
  }, 30000)

  test('P(A | A) = 1 (A normal)', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0))  // Make A normal
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)
    const propA = sentenceToProposition(tt, A)

    // P(A | A) = 1
    expect(model.conditionalProbability(propA, propA)).toBe(1)
  }, 30000)

  test('P(φ | ⊥) = 1 (abnormal conditioning)', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)
    const bottom = sentenceToProposition(tt, val(false))
    const propA = sentenceToProposition(tt, A)

    // ⊥ is always abnormal
    expect(model.isAbnormal(bottom)).toBe(true)

    // P(A | ⊥) = 1
    expect(model.conditionalProbability(propA, bottom)).toBe(1)
  }, 30000)

  test('P(A ∧ B | A) + P(A ∧ ¬B | A) = 1', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0))  // Make A normal
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)
    const propA = sentenceToProposition(tt, A)
    const propAB = sentenceToProposition(tt, and(A, B))
    const propANotB = sentenceToProposition(tt, and(A, not(B)))

    const prob1 = model.conditionalProbability(propAB, propA) ?? 1
    const prob2 = model.conditionalProbability(propANotB, propA) ?? 1

    // P(A∧B | A) + P(A∧¬B | A) = 1
    expect(prob1 + prob2).toBeCloseTo(1, 10)
  }, 30000)
})

describe('evaluateWithPopperModel', () => {
  test('compares exact decimal expressions without floating-point drift', () => {
    const constraint = assert_parse_constraint('0.1 + 0.2 = 0.3')
    const tt = new TruthTable(variables_in_constraints([constraint]))
    expect(evaluateWithPopperModelExact(tt, createStubPopperModel(tt), {
      tag: 'constraint', constraint
    })).toBe(true)
  })

  // A model with no sentence letters in which x = 0.
  const zero_x = (input: string) => {
    const constraint = assert_parse_constraint(input)
    const tt = new TruthTable({ real: ['x'], sentence: [] })
    const model: PopperModel = { ...createStubPopperModel(tt), realVarValues: new Map([['x', EXACT_ZERO]]) }
    return { tt, model, constraint, expr: { tag: 'constraint' as const, constraint } }
  }

  test('a comparison with an undefined term is false, in whatever order it is evaluated', () => {
    const cases: [string, boolean, boolean][] = [
      // [input, truth value, has an undefined term]
      ['1/x = 2', false, true],
      ['1/x != 2', false, true],
      ['~(1/x = 2)', true, true],
      ['x^-1 < 5', false, true],
      ['(1 = 1) \\/ (1/x = 2)', true, true],
      ['(1/x = 2) \\/ (1 = 1)', true, true],
      ['(1/x = 2) & (1 = 1)', false, true],
      ['(1/x = 2) -> (1 = 2)', true, true],
      ['(1/x = 2) <-> (1 = 2)', true, true],
      ['x + 1 = 1', true, false],
      ['1/(x + 1) = 1', true, false],
    ]
    for (const [input, value, undefined_term] of cases) {
      const { tt, model, constraint, expr } = zero_x(input)
      expect([input, evaluateWithPopperModelExact(tt, model, expr)]).toEqual([input, value])
      expect([input, hasUndefinedTerm(tt, model, expr)]).toEqual([input, undefined_term])
      // The float evaluator follows the same rule.
      expect([input, evaluateConstraint(tt, model, constraint)]).toEqual([input, value])
    }
  })

  test('a real expression with an undefined term has no value', () => {
    const { tt, model } = zero_x('x = 0')
    for (const input of ['1/x', 'x^-2', '3 + 2/(x*5)']) {
      const real_expr = assert_parse_constraint(`${input} = 0`)
      if (real_expr.tag !== 'equal') throw new Error('Expected an equation')
      let error: unknown
      try {
        evaluateWithPopperModelExact(tt, model, { tag: 'real_expr', real_expr: real_expr.left })
      } catch (e) {
        error = e
      }
      expect([input, isDivisionByZero(error)]).toEqual([input, true])
      expect(hasUndefinedTerm(tt, model, { tag: 'real_expr', real_expr: real_expr.left })).toBe(true)
    }
  })

  test('the evaluator caps nested powers as the solver does', () => {
    const { tt, model, expr } = zero_x('((x + 1)^1024)^1024 = 1')
    expect(() => evaluateWithPopperModelExact(tt, model, expr)).toThrow('Nested exponents multiply')
    const small = zero_x('((x + 1)^16)^16 = 1')
    expect(evaluateWithPopperModelExact(small.tt, small.model, small.expr)).toBe(true)
  })
  test('evaluates simple probability', async () => {
    const constraints: Constraint[] = [
      eq(pr(A), lit(0.5))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)

    // Evaluate Pr(A | ⊤)
    const value = evaluateRealExpr(tt, model, pr(A))
    expect(value).toBeCloseTo(0.5, 5)
  }, 30000)

  test('evaluates constraint correctly', async () => {
    const constraints: Constraint[] = [
      gt(pr(A), lit(0.3))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)

    // The constraint Pr(A | ⊤) > 0.3 should evaluate to true
    const isTrue = evaluateConstraint(tt, model, gt(pr(A), lit(0.3)))
    expect(isTrue).toBe(true)
  }, 30000)

  test('evaluates arithmetic expressions', async () => {
    const constraints: Constraint[] = [
      eq(pr(A), lit(0.4)),
      eq(pr(B), lit(0.3))
    ]
    const tt = new TruthTable(variables_in_constraints(constraints))
    const result = await solveLPS(solver, tt, constraints, 2)

    expect(result.status).toBe('sat')
    if (result.status !== 'sat') return

    const model = lpsModelToPopperModel(tt, result.model)

    // Evaluate Pr(A) + Pr(B)
    const value = evaluateRealExpr(tt, model, plus(pr(A), pr(B)))
    expect(value).toBeCloseTo(0.7, 5)
  }, 30000)
})
