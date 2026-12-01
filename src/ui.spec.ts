// @vitest-environment jsdom
//
// Runs the whole app (text_to_display.ts with the real Z3) in jsdom, with no
// server and no browser. tests/simple.spec.js checks the same behaviour in
// Chromium; this file lets the unit-test run catch a broken interface too.
// The page is loaded once, so the tests share one page session, as a user's
// successive solves do.

import { beforeAll, describe, expect, test } from 'vitest'
import * as TestId from '../tests/test_ids'
import * as Constants from './constants'

const sleep = (ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms))

const until = async (condition: () => boolean, what: string, timeout_ms: number = 20_000): Promise<void> => {
  const start = Date.now()
  while (!condition()) {
    if (Date.now() - start > timeout_ms) {
      throw new Error(`Timed out waiting for ${what}`)
    }
    await sleep(10)
  }
}

const maybe_by_id = (id: string, root: ParentNode = document): HTMLElement | null =>
  root.querySelector<HTMLElement>(`[data-testid="${id}"]`)

const by_id = (id: string, root: ParentNode = document): HTMLElement => {
  const element = maybe_by_id(id, root)
  if (element === null) throw new Error(`No element with test id '${id}'`)
  return element
}

type Block = 'constraints' | 'eval'
const row_inputs = (block: Block): HTMLInputElement[] =>
  Array.from(by_id(block).querySelectorAll<HTMLInputElement>(`[data-testid="${block}-input"]`))
const row_outputs = (block: Block): HTMLElement[] =>
  Array.from(by_id(block).querySelectorAll<HTMLElement>(`[data-testid="${block}-output"]`))
const row_values = (block: Block): string[] => row_inputs(block).map((input) => input.value)

const find_button = () => by_id(TestId.find_model) as HTMLInputElement
const save_buttons = () => Array.from(document.querySelectorAll<HTMLInputElement>('input[type=button]')).filter((b) => b.value === 'Save table as image')
const state_text = () => by_id(TestId.state_display_id).textContent ?? ''
const global_error_shown = () => document.querySelector<HTMLElement>('.global-error')?.style.display !== 'none'

// Types into a row the way a user does: the textbox changes at once, and the
// app parses it after its debounce.
const type_into = (input: HTMLInputElement | HTMLTextAreaElement, text: string): void => {
  input.value = text
  input.dispatchEvent(new Event('input', { bubbles: true }))
}

const settle = () => sleep(3 * Constants.DEFAULT_DEBOUNCE_MS)

// Replaces every row of a block through its batch box, as "Parse" does.
const set_rows = async (block: Block, lines: string[]): Promise<void> => {
  type_into(by_id(`${block}-batch-textbox`) as HTMLTextAreaElement, lines.join('\n'))
  by_id(`${block}-batch-parse`).click()
  await until(() => JSON.stringify(row_values(block)) === JSON.stringify(lines), `the ${block} rows to be set`)
  await sleep(20)
}

const click_find = async (): Promise<void> => {
  await until(() => !find_button().disabled, 'Find Model to be enabled')
  find_button().click()
}

const solve = async (lines: string[], expected: string, timeout_ms: number = 20_000): Promise<void> => {
  await set_rows('constraints', lines)
  await click_find()
  await until(() => state_text().includes(expected), `'${expected}' (the state display says '${state_text()}')`, timeout_ms)
}

const set_timeout_seconds = (seconds: number): void => {
  const input = by_id(TestId.timeout.seconds) as HTMLInputElement
  input.value = seconds.toString()
  input.dispatchEvent(new Event('change', { bubbles: true }))
}

const THIRTEEN_LETTERS = 'Pr(A & B & C & D & E & F & G & H & I & J & K & L & M | true) = 1'

// A problem Z3 cannot decide within a few seconds.
const HARD = [
  'Pr(X & Y | true) = Pr(X | true) * Pr(Y | true)',
  'Pr(X & Z | true) = Pr(X | true) * Pr(Z | true)',
  'Pr(Y & Z | true) = Pr(Y | true) * Pr(Z | true)',
  'Pr(X & U | true) = Pr(X | true) * Pr(U | true)',
  'Pr(Y & U | true) = Pr(Y | true) * Pr(U | true)',
  'Pr(Z & U | true) = Pr(Z | true) * Pr(U | true)',
  'Pr(X & Y & Z | true) = Pr(X | true) * Pr(Y | true) * Pr(Z | true)',
  'Pr(X & Y & U | true) = Pr(X | true) * Pr(Y | true) * Pr(U | true)',
  'Pr(X & Z & U | true) = Pr(X | true) * Pr(Z | true) * Pr(U | true)',
  'Pr(Y & Z & U | true) = Pr(Y | true) * Pr(Z | true) * Pr(U | true)',
  'Pr(X & Y & Z & U | true) != Pr(X | true) * Pr(Y | true) * Pr(Z | true) * Pr(U | true)',
]

beforeAll(async () => {
  document.body.innerHTML = '<div id="app"></div>'
  await import('./text_to_display')
  await until(() => by_id(TestId.z3_status).textContent === '', 'Z3 to load', 60_000)
}, 90_000)

describe('the app in jsdom', () => {
  test('Find Model needs every row to parse', async () => {
    expect(find_button().disabled).toBe(true)

    // An upper-case letter outside Pr(...) is a syntax error, not a variable.
    type_into(row_inputs('constraints')[0], 'Pr(A | true) > B')
    await settle()
    expect(find_button().disabled).toBe(true)

    type_into(row_inputs('constraints')[0], 'Pr(A | true) > x')
    await until(() => !find_button().disabled, 'Find Model to be enabled')

    // Editing invalidates the row at once, before the debounced parse.
    type_into(row_inputs('constraints')[0], 'Pr(A | true) = ')
    await sleep(0)
    expect(find_button().disabled).toBe(true)
    await settle()
    expect(find_button().disabled).toBe(true)
    expect(global_error_shown()).toBe(false)
  })

  test('a SAT result shows the model, the variables and the evaluator', async () => {
    await solve(['Pr(A | true) = x', 'x = 1/3'], Constants.SAT)
    expect(by_id(TestId.model_table).textContent).toContain('Popper model found.')
    expect(by_id(TestId.variable_value('x')).textContent).toBe('13')  // the fraction 1/3 in MathML
    expect(by_id(TestId.variable_value('x')).querySelector('mfrac')).not.toBeNull()
    expect(document.body.textContent).toContain('Evaluate model')
    expect(document.body.textContent).toContain('Show full conditional probability table')
  })

  test('a failed solve does not leave the previous model on screen', async () => {
    await solve(['Pr(A & B | true) = Pr(A | true) * Pr(B | true)'], Constants.SAT)
    expect(maybe_by_id(TestId.model_table)).not.toBeNull()
    expect(save_buttons().length).toBe(1)

    await solve([THIRTEEN_LETTERS], 'at most 12 distinct sentence letters')
    expect(maybe_by_id(TestId.exception_id)).not.toBeNull()
    expect(maybe_by_id(TestId.model_table)).toBeNull()
    expect(document.body.textContent).not.toContain('Evaluate model')
    expect(save_buttons().length).toBe(0)
    expect(find_button().disabled).toBe(false)
  })

  test('controls of an earlier solve do not pile up', async () => {
    await solve(['Pr(A | true) = 1/2'], Constants.SAT)
    await click_find()
    await until(() => state_text().includes(Constants.SAT), 'the second SAT result')
    expect(save_buttons().length).toBe(1)

    await solve(['Pr(A | true) > 1'], Constants.UNSAT)
    expect(save_buttons().length).toBe(0)
    expect(maybe_by_id(TestId.model_table)).toBeNull()
    expect(document.body.textContent).not.toContain('Evaluate model')
  })

  test('real variables are shown with the model, even without sentence letters', async () => {
    await solve(['x^2 = 2 & x > 0'], Constants.SAT)
    expect(maybe_by_id(TestId.model_table)).toBeNull()
    expect(maybe_by_id(TestId.variable_table)).not.toBeNull()
    const value = by_id(TestId.variable_value('x'))
    expect(value.querySelector('msqrt')?.textContent).toBe('2')
    expect(value.textContent).toContain('1.4142')
    expect(document.body.textContent).toContain('Evaluate model')
    expect(document.body.textContent).not.toContain('Show full conditional probability table')
    expect(save_buttons().length).toBe(0)

    await solve(['x^2 = 2 & x < 0', 'y = -3/4', 'z^3 = 2'], Constants.SAT)
    expect(by_id(TestId.variable_value('x')).textContent).toContain('-1.4142')
    expect(by_id(TestId.variable_value('y')).textContent).toBe('-34')  // -(3/4) in MathML
    expect(by_id(TestId.variable_value('z')).textContent).toContain('Root #1 of ')

    // A model with neither sentence letters nor variables has nothing to evaluate.
    await solve(['1 = 1'], Constants.SAT)
    expect(document.body.textContent).toContain('Popper model found.')
    expect(maybe_by_id(TestId.variable_table)).toBeNull()
    expect(document.body.textContent).not.toContain('Evaluate model')
  })

  test('large exact values are displayed without rounding', async () => {
    await solve(['x = 12345678901234567891/100000000000000000000'], Constants.SAT)
    expect(by_id(TestId.variable_value('x')).textContent).toBe('12345678901234567891100000000000000000000')

    await solve(['Pr(A | true) = 12345678901234567891/100000000000000000000'], Constants.SAT)
    await set_rows('eval', ['Pr(A | true)', 'Pr(~A | true)'])
    await until(() => row_outputs('eval').every((output) => (output.textContent ?? '').includes('⟾')), 'the evaluations')
    expect(row_outputs('eval')[0].textContent).toContain('12345678901234567891')
    expect(row_outputs('eval')[1].textContent).toContain('87654321098765432109')
  })

  test('a surd with a negative coefficient is displayed with one minus sign', async () => {
    // Pr(A | true) is 1/√2 = (1/2)√2, so Pr(~A | true) is 1 - (1/2)√2.
    await solve(['Pr(A | true)^2 = 1/2'], Constants.SAT)
    await set_rows('eval', ['Pr(A | true)', 'Pr(~A | true)', '-Pr(A | true)'])
    await until(() => row_outputs('eval').every((output) => (output.textContent ?? '').includes('⟾')), 'the evaluations')
    const results = row_outputs('eval').map((output) => (output.textContent ?? '').split('⟾')[1])
    // MathML text: a fraction 1/2 reads "12", a root √2 reads "2".
    expect(results[0]).toBe('122')
    expect(results[1]).toBe('1-122')
    expect(results[2]).toBe('-122')
  })

  test('a variable Z3 left unassigned can be evaluated', async () => {
    await solve(['Pr(A | true) = 1/2 & 0*x = 0'], Constants.SAT)
    await set_rows('eval', [''])
    type_into(row_inputs('eval')[0], 'x')
    await until(() => (row_outputs('eval')[0].textContent ?? '').includes('⟾'), 'the evaluation of x')
    expect(row_outputs('eval')[0].textContent).not.toContain('Exception')
    expect(row_outputs('eval')[0].textContent).not.toContain('Undeclared')
  })

  test('the evaluator marks a result that depends on an undefined term', async () => {
    await solve(['x = 0', 'Pr(B | true) = 0', '(1 / x = 2) \\/ (1 = 1)'], Constants.SAT)
    await set_rows('eval', ['(1 / x = 2) \\/ (1 = 1)', '~(1 / x = 2)', '1 / x != 2', '1 / x', 'Pr(~B | B) = 1'])
    await until(() => row_outputs('eval').every((output) => (output.textContent ?? '').includes('⟾')), 'the evaluations')
    const outputs = row_outputs('eval').map((output) => (output.textContent ?? '').split('⟾')[1])
    expect(outputs[0]).toBe(`⊤ ${Constants.UNDEFINED_TERM_NOTE}`)
    expect(outputs[1]).toBe(`⊤ ${Constants.UNDEFINED_TERM_NOTE}`)
    expect(outputs[2]).toBe(`⊥ ${Constants.UNDEFINED_TERM_NOTE}`)
    expect(outputs[3]).toBe(Constants.DIV0)
    // Conditioning on an abnormal event is defined: the value is 1.
    expect(outputs[4]).toBe('⊤')
  })

  test('text being typed into an Evaluate row survives a solve finishing', async () => {
    await solve(['Pr(A | true) = 1/2'], Constants.SAT)
    await set_rows('eval', ['Pr(A | true)'])
    await until(() => (row_outputs('eval')[0].textContent ?? '').includes('⟾'), 'the first evaluation')

    // Start typing, then let a solve finish inside the debounce window.
    type_into(row_inputs('eval')[0], 'Pr(~A | true) + 1')
    // The preview of the old text stays (dimmed) while the new text is pending.
    expect(row_outputs('eval')[0].textContent).toContain('⟾')
    expect(row_outputs('eval')[0].classList.contains('updating')).toBe(true)
    find_button().click()
    await until(() => state_text().includes(Constants.SAT), 'the SAT result')
    expect(row_values('eval')).toEqual(['Pr(~A | true) + 1'])
    await settle()
    expect(row_values('eval')).toEqual(['Pr(~A | true) + 1'])
    expect((row_outputs('eval')[0].textContent ?? '').split('⟾')[1]).toBe('32')  // 3/2 in MathML
  })

  test('Backspace at the start of the first row does not merge it into the second row', async () => {
    await set_rows('constraints', ['Pr(A | true) = 1', 'Pr(B | true) = 1'])
    const backspace_at_start = async (input: HTMLInputElement): Promise<void> => {
      input.focus()
      input.setSelectionRange(0, 0)
      input.dispatchEvent(new KeyboardEvent('keydown', { key: 'Backspace', bubbles: true, cancelable: true }))
      await settle()
    }

    await backspace_at_start(row_inputs('constraints')[0])
    expect(row_values('constraints')).toEqual(['Pr(A | true) = 1', 'Pr(B | true) = 1'])

    // At the start of a later row it still joins onto the end of the row above.
    await backspace_at_start(row_inputs('constraints')[1])
    expect(row_values('constraints')).toEqual(['Pr(A | true) = 1Pr(B | true) = 1'])

    // An empty first row is removed.
    await set_rows('constraints', ['', 'Pr(B | true) = 1'])
    await backspace_at_start(row_inputs('constraints')[0])
    expect(row_values('constraints')).toEqual(['Pr(B | true) = 1'])
  })

  test('reaching a time limit is reported as such', async () => {
    // The Timeout box is the shorter limit.
    set_timeout_seconds(1)
    await solve(HARD, Constants.UNKNOWN)
    expect(state_text()).toBe(Constants.unknown_after_timeout(1))

    // With time to spare, the limit on a single solver check stops the search.
    set_timeout_seconds(60)
    await solve(HARD, Constants.UNKNOWN)
    expect(state_text()).toBe(Constants.unknown_after_check_limit(1, 1))
    expect(find_button().disabled).toBe(false)
    expect(global_error_shown()).toBe(false)
  }, 60_000)

  test('a cancel keeps its message when Z3 finishes reloading', async () => {
    await set_rows('constraints', HARD)
    await click_find()
    expect(find_button().disabled).toBe(true)
    await sleep(50)
    by_id(TestId.cancel_id).click()
    await until(() => state_text().includes(Constants.CANCELLED), 'the cancellation', 30_000)
    // Z3 reloads after a cancel. Find Model stays disabled until it is ready,
    // and the result on screen is not replaced when it is.
    await until(() => by_id(TestId.z3_status).textContent === '', 'Z3 to reload', 60_000)
    await sleep(50)
    expect(state_text()).toBe(Constants.CANCELLED)
    expect(find_button().disabled).toBe(false)

    await solve(['Pr(A | true) = 1/2'], Constants.SAT)
    expect(global_error_shown()).toBe(false)
  }, 120_000)

  test('many solves in one session keep working', async () => {
    await set_rows('constraints', ['Pr(A | true) = 1/2'])
    // One Z3 context per check used to exhaust Z3's memory after about 186 checks.
    for (let i = 0; i < 260; i++) {
      await click_find()
      expect(state_text()).toContain(Constants.SEARCH)
      await until(() => state_text().includes(Constants.SAT), `SAT on solve ${i + 1} (the state display says '${state_text()}')`)
    }
    expect(global_error_shown()).toBe(false)
  }, 300_000)
})
