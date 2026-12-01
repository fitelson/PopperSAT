import { describe, test, expect } from 'vitest'
import { exact_number_to_model_assignment_output, exactCompare, exactFromRational, exactFromSurd, exactToString, model_assignment_output_to_exact, model_assignment_output_to_string, ModelAssignmentOutput, parse_to_assignment, poly_s, rational, rationalFromDecimalString, rationalFromInt, run_solve_cancel_logic, surd } from './z3_integration'
import { parse_s } from './pr_sat'
import { S } from './s'
import { sleep } from './utils'

describe('exact arithmetic', () => {
  test('parses large decimal integers without precision loss', () => {
    expect(rationalFromDecimalString('9007199254740993')).toEqual({ numer: 9007199254740993n, denom: 1n })
  })
  test('compares quadratic surds exactly', () => {
    const sqrt2 = exactFromSurd(surd(rationalFromInt(0), rationalFromInt(1), 2n))
    expect(exactCompare(sqrt2, exactFromRational(rationalFromInt(1)))).toBe(1)
    expect(exactCompare(sqrt2, exactFromRational(rationalFromInt(2)))).toBe(-1)
  })
})

describe('parse_to_assignment', () => {
  describe('negative', () => {
    test('negative rational', () => {
      const s: S = ['-', ['/', '3', '16']]
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'negative', inner: { tag: 'rational', numerator: { tag: 'literal', value: 3 }, denominator: { tag: 'literal', value: 16 } } }
      expect(parsed).toEqual(expected)
    })
  })
  describe('root-obj', () => {
    test('degree 1', () => {
      // Not sure if this will ever be output from a z3 model but its fine.
      const s: S = ['root-obj', ['+', ['*', '3', 'x'], '5'], '1']
      const ps: S = ['root-obj', poly_s([3, 5]), '1']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 1, coefficients: [3, 5], index: 1 }
      expect(parsed).toEqual(expected)
    })
    test('degree 2', () => {
      const s: S = ['root-obj', ['+', ['*', '3', ['^', 'x', '2']], ['*', '5', 'x'], '4'], '1']
      const ps: S = ['root-obj', poly_s([3, 5, 4]), '1']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, coefficients: [3, 5, 4], index: 1 }
      expect(parsed).toEqual(expected)
    })
    test('degree 3', () => {
      const s: S = ['root-obj', ['+', ['*', '3', ['^', 'x', '3']], ['*', '5', ['^', 'x', '2']], ['*', '4', 'x'], '1'], '3']
      const ps: S = ['root-obj', poly_s([3, 5, 4, 1]), '3']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 3, coefficients: [3, 5, 4, 1], index: 3 }
      expect(parsed).toEqual(expected)
    })
    test('degree 11', () => {
      // z3 is not guarunteed to explicitly include the coefficient when it's equal to 1 as far as I know, so I
      // need to handle the case where it's implicit.
      const s: S = ['root-obj', ['+', ['*', '3', ['^', 'x', '11']], ['*', '5', ['^', 'x', '10']], ['*', '4', ['^', 'x', '9']], ['*', '1', ['^', 'x', '8']], ['*', '5', ['^', 'x', '7']], ['*', '8', ['^', 'x', '6']], ['*', '19', ['^', 'x', '5']], ['*', '31', ['^', 'x', '4']], ['*', '9', ['^', 'x', '3']], ['*', '7', ['^', 'x', '2']], ['*', '2', 'x'], '89'], '8']
      // const ps: S = ['root-obj', poly([3, 5, 4, 1, 5, 8, 19, 31, 9, 7, 2, 89]), '8']
      // expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 11, coefficients: [3, 5, 4, 1, 5, 8, 19, 31, 9, 7, 2, 89], index: 8 }
      expect(parsed).toEqual(expected)
    })
    test('degree 11 leave 1s implicit', () => {
      // z3 is not guarunteed to explicitly include the coefficient when it's equal to 1 as far as I know, so I
      // need to handle the case where it's implicit.
      const s: S = ['root-obj', ['+', ['*', '3', ['^', 'x', '11']], ['*', '5', ['^', 'x', '10']], ['*', '4', ['^', 'x', '9']], ['^', 'x', '8'], ['*', '5', ['^', 'x', '7']], ['*', '8', ['^', 'x', '6']], ['*', '19', ['^', 'x', '5']], ['*', '31', ['^', 'x', '4']], ['*', '9', ['^', 'x', '3']], ['*', '7', ['^', 'x', '2']], ['*', '2', 'x'], '89'], '8']
      const ps: S = ['root-obj', poly_s([3, 5, 4, 1, 5, 8, 19, 31, 9, 7, 2, 89]), '8']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 11, coefficients: [3, 5, 4, 1, 5, 8, 19, 31, 9, 7, 2, 89], index: 8 }
      expect(parsed).toEqual(expected)
    })
    test('badly ordered terms', () => {
      const s: S = ['root-obj', ['+', '1', ['^', 'x', '2']], '1']
      // const parsed = parse_to_assignment(s)
      // expect(parsed).toEqual(true)
      expect(() => parse_to_assignment(s)).toThrow()
    })
    test('mostly zeroes', () => {
      const s: S = ['root-obj', ['+', ['^', 'x', '2'], '1'], '1']
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, coefficients: [1, 0, 1], index: 1 }
      expect(parsed).toEqual(expected)
    })
    test('degree 11 with some zeroes', () => {
      const s: S = ['root-obj', ['+', ['*', '3', ['^', 'x', '11']], ['*', '5', ['^', 'x', '10']], ['*', '4', ['^', 'x', '9']], ['^', 'x', '8'], ['*', '5', ['^', 'x', '7']], ['*', '8', ['^', 'x', '6']], ['*', '31', ['^', 'x', '4']], ['*', '9', ['^', 'x', '3']], ['*', '2', 'x'], '89'], '8']
      const ps: S = ['root-obj', poly_s([3, 5, 4, 1, 5, 8, 0, 31, 9, 0, 2, 89]), '8']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 11, coefficients: [3, 5, 4, 1, 5, 8, 0, 31, 9, 0, 2, 89], index: 8 }
      expect(parsed).toEqual(expected)
    })
    test('with negative coefficients', () => {
      const s: S = ['root-obj', ['+', ['*', ['-', '3'], ['^', 'x', '3']], ['*', '5', ['^', 'x', '2']], ['*', ['-', '4'], 'x'], ['-', '1']], '3']
      const ps: S = ['root-obj', poly_s([-3, 5, -4, -1]), '3']
      expect(ps).toEqual(s)
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 3, coefficients: [-3, 5, -4, -1], index: 3 }
      expect(parsed).toEqual(expected)
    })
    test('implicit 1 with no exp (so just \'x\')', () => {
      const s: S = ['root-obj', ['+', ['^', 'x', '2'], 'x', '1'], '1']
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, coefficients: [1, 1, 1], index: 1 }
      expect(parsed).toEqual(expected)
    })
    test('implicit -1 with no exp (so just \'x\')', () => {
      const s: S = ['root-obj', ['+', ['^', 'x', '2'], ['-', 'x'], '1'], '1']
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, coefficients: [1, -1, 1], index: 1 }
      expect(parsed).toEqual(expected)
    })
    test('implicit -1 with exp (like \'-x^2\')', () => {
      const s: S = ['root-obj', ['+', ['-', ['^', 'x', '2']], 'x', '1'], '1']
      const parsed = parse_to_assignment(s)
      const expected: ModelAssignmentOutput = { tag: 'generic-root-obj', degree: 2, coefficients: [-1, 1, 1], index: 1 }
      expect(parsed).toEqual(expected)
    })
  })
})

describe('exact model values', () => {
  test('integers beyond the safe range keep their exact digits', () => {
    expect(parse_to_assignment(['/', '12345678901234567891.0', '100000000000000000000.0'])).toEqual({
      tag: 'rational',
      numerator: { tag: 'literal', value: 12345678901234567000, source: '12345678901234567891' },
      denominator: { tag: 'literal', value: 100000000000000000000, source: '100000000000000000000' },
    })
    expect(parse_to_assignment('3.0')).toEqual({ tag: 'literal', value: 3 })
    expect(model_assignment_output_to_string(parse_to_assignment(['/', '1.0', '3000000000000000000000000.0']))).toEqual('1 / 3000000000000000000000000')
  })
  test('large root-obj coefficients keep their exact digits', () => {
    const parsed = parse_to_assignment(['root-obj', ['+', ['*', '100000000000000000', ['^', 'x', '2']], ['-', '12345678901234567']], '2'])
    expect(parsed).toEqual({
      tag: 'generic-root-obj', degree: 2, index: 2,
      coefficients: [100000000000000000, 0, -12345678901234568],
      coefficient_sources: ['100000000000000000', '0', '-12345678901234567'],
    })
  })

  // What Z3 prints for a model value, read exactly.
  const exact_of = (sexpr: string): string | undefined => {
    const exact = model_assignment_output_to_exact(parse_to_assignment(parse_s(sexpr)))
    return exact === undefined ? undefined : exactToString(exact)
  }
  test('rationals of either sign are read exactly', () => {
    expect(exact_of('3.0')).toEqual('3')
    expect(exact_of('(- 3.0)')).toEqual('-3')
    expect(exact_of('(/ 1.0 2.0)')).toEqual('1/2')
    // A negative rational used to be read as 0.
    expect(exact_of('(- (/ 1.0 2.0))')).toEqual('-1/2')
    expect(exact_of('(/ 12345678901234567891.0 100000000000000000000.0)')).toEqual('12345678901234567891/100000000000000000000')
    expect(exact_of('(- 12345678901234567891234567890.0)')).toEqual('-12345678901234567891234567890')
  })
  test('quadratic roots are read exactly', () => {
    // The x² coefficient is implicit here; this used to be read as 0.
    expect(exact_of('(root-obj (+ (^ x 2) (- 2)) 2)')).toEqual('√2')
    expect(exact_of('(root-obj (+ (^ x 2) (- 2)) 1)')).toEqual('-√2')
    expect(exact_of('(root-obj (+ (* 3 (^ x 2)) (* (- 2) x) (- 7)) 2)')).toEqual('1/3 + 1/3√22')
    expect(exact_of('(root-obj (+ (* 3 (^ x 2)) (* (- 2) x) (- 7)) 1)')).toEqual('1/3 - 1/3√22')
    // 8 = 2²·2, so √8 = 2√2.
    expect(exact_of('(root-obj (+ (^ x 2) (- 8)) 2)')).toEqual('2√2')
    // A negative leading coefficient: -x² + 2 has the same roots as x² - 2.
    expect(exact_of('(root-obj (+ (- (^ x 2)) 2) 1)')).toEqual('-√2')
    // A perfect-square discriminant gives a rational.
    expect(exact_of('(root-obj (+ (* 4 (^ x 2)) (- 1)) 2)')).toEqual('1/2')
    // Coefficients beyond the range of a double: -√(12345678901234567/10¹⁷) = -√123456789012345670/10⁹.
    expect(exact_of('(root-obj (+ (* 100000000000000000 (^ x 2)) (- 12345678901234567)) 1)'))
      .toEqual('-1/1000000000√123456789012345670')
  })
  test('a huge radicand is handled without trial division to its square root', () => {
    const start = performance.now()
    // 12345678901234567891 has no small square factor.
    expect(exact_of('(root-obj (+ (^ x 2) (- 12345678901234567891)) 2)')).toEqual('√12345678901234567891')
    // A perfect square far beyond the trial-division limit.
    expect(exactToString(exactFromSurd(surd(rationalFromInt(0), rationalFromInt(1), 12345678901234567891n ** 2n)))).toEqual('12345678901234567891')
    expect(performance.now() - start).toBeLessThan(2000)
  })
  test('roots of higher degree and non-numbers have no exact form', () => {
    expect(exact_of('(root-obj (+ (^ x 3) (- 2)) 1)')).toBeUndefined()
    expect(model_assignment_output_to_exact({ tag: 'unknown', s: ['foo', 'bar'] })).toBeUndefined()
  })
  test('exact numbers convert to the display form and back', () => {
    const cases = [
      exactFromRational(rationalFromInt(0)),
      exactFromRational(rationalFromInt(-7)),
      exactFromRational(rational(-12345678901234567891n, 100000000000000000000n)),
      exactFromSurd(surd(rational(1n, 3n), rational(-1n, 3n), 22n)),
      exactFromSurd(surd(rationalFromInt(0), rationalFromInt(-1), 2n)),
    ]
    for (const exact of cases) {
      const output = exact_number_to_model_assignment_output(exact)
      expect(model_assignment_output_to_exact(output)).toEqual(exact)
    }
    // A negative coefficient is a `negative` around its magnitude.
    expect(exact_number_to_model_assignment_output(exactFromSurd(surd(rationalFromInt(1), rational(-1n, 2n), 2n)))).toEqual({
      tag: 'surd',
      a: { tag: 'literal', value: 1, source: '1' },
      b: { tag: 'negative', inner: { tag: 'rational', numerator: { tag: 'literal', value: 1, source: '1' }, denominator: { tag: 'literal', value: 2, source: '2' } } },
      c: 2,
      cSource: '2',
    })
  })
})

describe('WrappedSolver', () => {
  describe('solve stuff', () => {
    type R = 'finished' | 'cancelled' | 'slow-cancelled'
    const test_cancel = async (
      config: {
        time_before_cancel_ms: number,
        cancel_timeout_ms: number,
        time_to_actually_cancel_ms: number,
        ignore_abort: boolean,
        fudge_ms: number,
      },
      expected_result: R,
    ) => {
      const on_run_timeout = config.time_before_cancel_ms * 200
      const expected_cancel_time = config.time_before_cancel_ms +
        (expected_result === 'slow-cancelled' ? config.cancel_timeout_ms : config.time_to_actually_cancel_ms)
      const ac =  new AbortController

      const on_run = async (signal?: AbortSignal): Promise<R> => {
        const inner_controller = new AbortController()
        const inner_on_cancel = async () => {
          // wait a bit before actually aborting.
          await sleep(config.time_to_actually_cancel_ms)
          if (!config.ignore_abort) {
            inner_controller.abort()  // don't actually abort!
          }
        }
        signal?.addEventListener('abort', inner_on_cancel)
        await sleep(on_run_timeout, inner_controller.signal)
        return 'finished'
      }
      const on_cancel = async (): Promise<R> => {
        return 'cancelled'
      }
      const on_slow_cancel = async (): Promise<R> => {
        return 'slow-cancelled'
      }

      const start = performance.now()
      const [result] = await Promise.all([
        run_solve_cancel_logic(on_run, on_cancel, on_slow_cancel, config.cancel_timeout_ms, ac.signal),
        (async () => {
          await sleep(config.time_before_cancel_ms)
          ac.abort()
        })(),
      ])
      expect(result).toEqual(expected_result)  // slow-cancelled because on_cancel clearly didn't work if on_run is still going.
      const actual_time = performance.now() - start

      expect(Math.abs(actual_time - expected_cancel_time)).toBeLessThan(config.fudge_ms)
    }

    test('cancel within cancel timeout', async () => {
      await test_cancel({
        time_before_cancel_ms: 10,
        cancel_timeout_ms: 50,
        time_to_actually_cancel_ms: 30,
        fudge_ms: 20,
        ignore_abort: false,
      }, 'cancelled')
    })
    test('cancel after cancel timeout', async () => {
      await test_cancel({
        time_before_cancel_ms: 10,
        cancel_timeout_ms: 50,
        time_to_actually_cancel_ms: 60,
        fudge_ms: 20,
        ignore_abort: false,
      }, 'slow-cancelled')
    })

    test('cancel within cancel timeout, but solve ignores the signal', async () => {
      await test_cancel({
        time_before_cancel_ms: 10,
        cancel_timeout_ms: 50,
        time_to_actually_cancel_ms: 30,
        fudge_ms: 20,
        ignore_abort: true,
      }, 'slow-cancelled')
    })
    test('cancel after cancel timeout, but solve ignores the signal', async () => {
      await test_cancel({
        time_before_cancel_ms: 10,
        cancel_timeout_ms: 50,
        time_to_actually_cancel_ms: 60,
        fudge_ms: 20,
        ignore_abort: true,
      }, 'slow-cancelled')
    })

    test('cancel timeout includes cancellation cleanup', async () => {
      const ac = new AbortController()
      const start = performance.now()
      const resultPromise = run_solve_cancel_logic(
        async () => await new Promise<R>(() => {}),
        async () => {
          await sleep(200)
          return 'cancelled'
        },
        async () => 'slow-cancelled',
        20,
        ac.signal,
      )
      ac.abort()
      expect(await resultPromise).toEqual('slow-cancelled')
      // The slow path fires after 20 ms; it must not wait for the 200 ms cleanup.
      expect(performance.now() - start).toBeLessThan(190)
    })
  })
})
