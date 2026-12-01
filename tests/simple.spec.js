import { test, expect } from '@playwright/test'
import * as TestId from './test_ids.ts'

const Constants = {
  DEFAULT_DEBOUNCE_MS: 150,
  SAT: 'Constraints are SATisfiable!',
  UNSAT: 'Constraints are UNSATisfiable!',
  UNKNOWN: 'Unable to determine if constraints are satisfiable',
  CANCELLED: 'Solve was cancelled',
  SEARCH: 'Searching for model satisfying constraints...',
  DIV0: 'Division by zero!',
  UNDEFINED_TERM_NOTE: '(a term is undefined in this model: zero denominator)',
  NO_MODEL: 'No model to evaluate!',
  CANCEL_OVERRIDE_TIMEOUT_MS: 5 * 1000,
}

const URL = 'http://127.0.0.1:5173/'
const DEFAULT_TIMEOUT = 20_000

const to_load = async (page) => {
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
}

const expect_state_display = async (page, text, timeout_ms) => {
  const state_display = page.getByTestId(TestId.state_display_id)
  await expect(state_display).toContainText(text, { timeout: timeout_ms })
}

const find_model = async (page, with_result, timeout_ms) => {
  const state_display = page.getByTestId(TestId.state_display_id)
  const find_button = page.getByTestId(TestId.find_model)
  await expect(find_button).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button.click()
  // Right after we click, we want to be searching!
  await state_display.getByText(Constants.SEARCH).isVisible()

  if (with_result === 'sat') {
    await expect(state_display).toContainText(Constants.SAT, { timeout: timeout_ms })
  } else if (with_result === 'unsat') {
    await expect(state_display).toContainText(Constants.UNSAT, { timeout: timeout_ms })
  } else if (with_result === 'unknown') {
    await expect(state_display).toContainText(Constants.UNKNOWN, { timeout: timeout_ms })
  } else if (with_result === 'cancelled') {
    // expect(state_display).toContainText(Constants.CANCELLED)
  } else {
    throw new Error(`find_model fallthrough: ${with_result}`)
  }
}

test('single constraint', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  await set_block_input(page, test_ids, ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)'])
  await find_model(page, 'sat')

  await expect(page.getByText('Popper model found.')).toBeVisible()
  await expect(page.getByText('Show full conditional probability table')).toBeVisible()
  await expect(page.getByText(Constants.SAT)).toBeVisible()
});

test('adding a bunch of constraints', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const n_constraints = 10
  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.newline).click()
  }

  const si = page.getByTestId(test_ids.split.single.get(n_constraints - 1))
  await expect(si).toBeVisible()
})

test('adding then removing a bunch of constraints', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const n_constraints = 10
  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.newline).click()
  }

  const si = page.getByTestId(test_ids.split.single.get(n_constraints - 1))
  await expect(si).toBeVisible()

  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.close).click()
    await expect(si).not.toBeVisible()
  }
})

test('multiple constraints', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  await set_block_input(page, test_ids, [
    'Pr(A & B & C | true) = Pr(A | true) * Pr(B | true) * Pr(C | true)',
    'Pr(A & B | true) = Pr(A | true) * Pr(B | true)',
    'Pr(A & C | true) = Pr(A | true) * Pr(C | true)',
    'Pr(B & C | true) = Pr(B | true) * Pr(C | true)',
  ])

  await find_model(page, 'sat')
  await expect(page.getByText('Popper model found.')).toBeVisible()
  await expect(page.getByText('Show full conditional probability table')).toBeVisible()
  await expect(page.getByText(Constants.SAT)).toBeVisible()
})

test('weird model', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  await set_block_input(page, test_ids, [
    'Pr(A & B & C | true) > Pr(A & B | true) * Pr(C | true)',
    'Pr(A & B | true) = Pr(A | true) * Pr(B | true)',
    'Pr(A & C | true) = Pr(A | true) * Pr(C | true)',
    'Pr(B & C | true) = Pr(B | true) * Pr(C | true)',
    'Pr(A & B | true) = Pr(C | true)',
  ])

  await find_model(page, 'sat')
  // await expect(page.getByTestId(TestId.state_display_id)).toBeVisible()
  // await expect(page.getByText(Constants.SAT)).toBeVisible({ timeout: DEFAULT_TIMEOUT })  // Done searching for the model.
  await expect(page.getByTestId(TestId.exception_id)).not.toBeVisible()
})

test('show and hide batch input', async ({ page }) => {
  await to_load(page)

  const test_ids = TestId.generic_multi_input('constraints')
  const toggle_button = page.getByTestId(test_ids.toggle)
  const textbox = page.getByTestId(test_ids.batch.textbox)
  const parse_button = page.getByTestId(test_ids.batch.parse)

  await expect(textbox).not.toBeVisible()
  await expect(parse_button).not.toBeVisible()

  await toggle_button.click()
  await expect(textbox).toBeVisible()
  await expect(parse_button).toBeVisible()

  await toggle_button.click()
  await expect(textbox).not.toBeVisible()
  await expect(parse_button).not.toBeVisible()
})

const set_block_input = async (page, test_ids, constraints_text) => {
  const toggle_button = page.getByTestId(test_ids.toggle)
  const textbox = page.getByTestId(test_ids.batch.textbox)
  const parse_button = page.getByTestId(test_ids.batch.parse)

  const originally_visible = await textbox.isVisible()
  if (!originally_visible) {
    await toggle_button.click()
  }

  await textbox.fill(constraints_text.join('\n'))
  await page.waitForTimeout(Constants.DEFAULT_DEBOUNCE_MS)
  await parse_button.click()

  if (!originally_visible) {
    await toggle_button.click()
  }
}

test('parse from batch input', async ({ page }) => {
  await to_load(page)

  const test_ids = TestId.generic_multi_input('constraints')
  const inputs = [
    'Pr(A & B & C | true) = Pr(A | true) * Pr(B | true) * Pr(B | true)',
    'Pr(A & B | true) = Pr(A | true) * Pr(B | true)',
    'Pr(B & C | true) = Pr(B | true) * Pr(C | true)',
    'Pr(A & C | true) = Pr(A | true) * Pr(C | true)',
  ]

  await set_block_input(page, test_ids, inputs)

  for (const [index, text] of inputs.entries()) {
    const element = page.getByTestId(test_ids.split.single.get(index))
    const element_textbox = element.getByTestId(test_ids.split.input)
    await expect(element_textbox).toBeVisible()
    await expect(element_textbox).toHaveValue(text)
  }
})

test('editing a parsed constraint immediately disables stale solving', async ({ page }) => {
  await to_load(page)
  const ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, ids, ['Pr(A | true) = 1'])
  const findButton = page.getByTestId(TestId.find_model)
  await expect(findButton).toBeEnabled()

  const first = page.getByTestId(ids.split.single.get(0))
  await first.getByTestId(ids.split.input).fill('Pr(A | true) =')
  await expect(findButton).toBeDisabled()
})

test('empty timeout input restores a valid default', async ({ page }) => {
  await to_load(page)
  const seconds = page.getByTestId(TestId.timeout.id).getByTestId(TestId.timeout.seconds)
  await seconds.fill('')
  await seconds.press('Tab')
  await expect(seconds).toHaveValue('60')

  const ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, ids, ['Pr(A | true) = 1'])
  await find_model(page, 'sat')
})

test('oversized truth tables fail cleanly', async ({ page }) => {
  await to_load(page)
  const ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, ids, [
    'Pr(A & B & C & D & E & F & G & H & I & J & K & L & M | true) = 1',
  ])
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('at most 12 distinct sentence letters')
})

test('zero-atom arithmetic model hides the table UI and shows its variables', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, [
    'x = 0',
    '(1 = 1) \\/ (1 / x = 2)',
  ])

  await find_model(page, 'sat')

  await expect(page.getByText('Popper model found.')).toBeVisible()
  await expect(page.getByText('Conditional probability table')).not.toBeVisible()
  await expect(page.getByText('Show full conditional probability table')).not.toBeVisible()
  await expect(page.getByText('Verify Popper\'s axioms')).not.toBeVisible()
  await expect(page.getByRole('button', { name: 'Save table as image' })).not.toBeVisible()
  // The model has a real variable, so its value and the evaluator are shown.
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByTestId(TestId.variable_value('x'))).toHaveText('0')
  await expect(page.getByText('Evaluate model')).toBeVisible()
})

test('zero-atom model without variables has nothing to evaluate', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['1 = 1'])
  await find_model(page, 'sat')

  await expect(page.getByText('Popper model found.')).toBeVisible()
  await expect(page.getByTestId(TestId.variable_table)).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).not.toBeVisible()
})

test('setting multiple evals at once', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A | true)', 'Pr(B | true)'])
  await expect(page.getByText('Exception')).not.toBeVisible()
})

test('detect division by zero', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A | true) / 0'])
  await expect(page.getByTestId(eval_test_ids.split.single.get(0))).toContainText(Constants.DIV0)
})

const cancel_solve = async (page, timeout_ms) => {
  const cancel_button = page.getByTestId(TestId.cancel_id)
  await cancel_button.click()

  const state_display = page.getByTestId(TestId.state_display_id)
  await expect(state_display).toContainText(Constants.CANCELLED, { timeout: timeout_ms })
}

  // This problem was picked because it should take a while to solve.
const LONGISH_SOLVE = [
  'Pr(B | A) > Pr(B | true)',
  'Pr(C | A) > Pr(C | true)',
  'Pr(C | A) - Pr(C | true) = Pr(C | A & B) - Pr(C | B)',
  'Pr(B \\/ C | A) <= Pr(B \\/ C | true)',
]
const MEDIUM_SOLVE = [
  'Pr(A & B | true) = Pr(A | true) * Pr(B | true)',
  'Pr(A & C | true) = Pr(A | true) * Pr(C | true)',
  'Pr(B & C | true) = Pr(B | true) * Pr(C | true)',
  'Pr(A & B & C | true) != Pr(A | true) * Pr(B | true) * Pr(C | true)',
]
const SUPER_LONG_SOLVE = [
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
const SHORT_WAIT_MS = 50

test('cancelling shows cancel message', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, LONGISH_SOLVE)

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)
  await cancel_solve(page, 20 * 1000)
})

const get_multi_input_block = (page, test_ids, split_input_start_index, n_split_inputs) => {
  const block = page.getByTestId(test_ids.id)
  const batch = block.getByTestId(test_ids.batch.id)
  const batch_textbox = block.getByTestId(test_ids.batch.textbox)
  const batch_parse_button = block.getByTestId(test_ids.batch.parse)
  const split_inputs = []

  // Won't always work starting from zero, so check difference in actual test-id index and expected input_index if the element appears missing.
  const start_index = split_input_start_index
  const end_index = start_index + n_split_inputs
  for (let input_index = start_index; input_index < end_index; input_index++) {
    const si = block.getByTestId(test_ids.split.single.get(input_index))
    split_inputs.push({
      element: si,
      input: si.getByTestId(test_ids.split.input),
      close: si.getByTestId(test_ids.split.close),
      newline: si.getByTestId(test_ids.split.newline),
      output: si.getByTestId(test_ids.split.output),
    })
  }

  return {
    element: block,
    batch: {
      element: batch,
      textbox: batch_textbox,
      parse_button: batch_parse_button,
    },
    splits: split_inputs,
  }
}

const expect_disabled = async (loc, disabled) => {
  if (disabled) {
    await expect(loc).toBeDisabled()
  } else {
    await expect(loc).not.toBeDisabled()
  }
}

const expect_multi_input_block_disabled = async (block, disabled) => {
  if (await block.batch.element.isVisible()) {
    await expect_disabled(block.batch.textbox, disabled)
    await expect_disabled(block.batch.parse_button, disabled)
  }

  for (const si of block.splits) {
    await expect_disabled(si.close, disabled)
    await expect_disabled(si.input, disabled)
    await expect_disabled(si.newline, disabled)
  }
}

test('disable all input elements during solve', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, true)
})

test('re-enable all input elements on cancel', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)
  await cancel_solve(page, Constants.CANCEL_OVERRIDE_TIMEOUT_MS + 10 * 1000)  // Boooo!

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, false)
})

test('re-enable all input elements on solve', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)']
  await set_block_input(page, constraint_test_ids, constraint_input_array)
  await find_model(page, 'sat')

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, false)
})

test('cancel takes at most a few seconds on long solves', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(30 * 1000)
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = SUPER_LONG_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(500)

  await cancel_solve(page, Constants.CANCEL_OVERRIDE_TIMEOUT_MS + 2000)  // booooooo
})

test('eval during 2nd solve says no model', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array1 = ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)']
  await set_block_input(page, constraint_test_ids, constraint_input_array1)
  await find_model(page, 'sat')

  const constraint_input_array2 = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)
  const second_solve = find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(A | true)', 'Pr(B | true)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, eval_input_array.length)
  await expect(eval_block.splits[0].output).toContainText(Constants.NO_MODEL)

  await cancel_solve(page)
  await second_solve
})

test('eval after 1st solve after invalidation does NOT say no model', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array1 = ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)']
  await set_block_input(page, constraint_test_ids, constraint_input_array1)
  await find_model(page, 'sat')

  const constraint_input_array2 = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(A | true)', 'Pr(B | true)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, eval_input_array.length)
  await expect(eval_block.splits[0].output).not.toContainText(Constants.NO_MODEL)
})

const set_timeout = async (page, total_seconds) => {
  const timeout_e = page.getByTestId(TestId.timeout.id)
  const seconds_e = timeout_e.getByTestId(TestId.timeout.seconds)
  await seconds_e.fill(total_seconds.toString())
}

test('disjunctive conditional cycle returns unsat instead of freezing', async ({ page }) => {
  await to_load(page)

  await set_timeout(page, 3)
  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, [
    'Pr(A | A \\/ B) = Pr(B | A \\/ B)',
    'Pr(B | B \\/ C) = Pr(C | B \\/ C)',
    'Pr(A | A \\/ C) != Pr(C | A \\/ C)',
  ])

  await find_model(page, 'unsat', 10 * 1000)
  await expect(page.getByTestId(TestId.exception_id)).not.toBeVisible()
})

test('conditional chain-rule disequality returns unsat instead of freezing', async ({ page }) => {
  await to_load(page)

  await set_timeout(page, 3)
  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, [
    'Pr(A & B & C | D) != Pr(C | A & B & D) * Pr(B | A & D) * Pr(A | D)',
  ])

  await find_model(page, 'unsat', 10 * 1000)
  await expect(page.getByTestId(TestId.exception_id)).not.toBeVisible()
})

test('eval after 2nd solve updates correctly with model', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(2 * 1000 * 60)  // 2 minutes to account for solve.
  await to_load(page)

  const solve_timeout_s = 2 * 60
  await set_timeout(page, solve_timeout_s)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = ['Pr(A & B | true) = Pr(A | true) * Pr(B | true)']
  await set_block_input(page, constraint_test_ids, constraint_input_array)
  await find_model(page, 'sat')

  const constraint_input_array2 = MEDIUM_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)
  const second_solve = find_model(page, 'sat', solve_timeout_s * 1000)
  // await find_model(page, 'sat', solve_timeout_s * 1000)
  await page.waitForTimeout(SHORT_WAIT_MS)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(-A & -B | true)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
  await second_solve
  await expect(eval_block.splits[0].output).not.toContainText(Constants.NO_MODEL)
})

// Regressions from the December 2026 code review.

const constraint_input = (page, index = 0) => {
  const test_ids = TestId.generic_multi_input('constraints')
  return page.getByTestId(test_ids.split.single.get(index)).getByTestId(test_ids.split.input)
}

const THIRTEEN_LETTERS = 'Pr(A & B & C & D & E & F & G & H & I & J & K & L & M | true) = 1'

// PopperSAT has no Regular option, so this is the Find Model rule on its own.
test('Find Model stays disabled for an invalid or empty input', async ({ page }) => {
  await to_load(page)
  const find = page.getByTestId(TestId.find_model)
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A | true) = ')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A | true) = 1/2')
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await expect(page.locator('.global-error')).toBeHidden()
})

test('a failed solve does not leave the previous model on screen', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A & B | true) = Pr(A | true) * Pr(B | true)')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()
  await expect(page.getByRole('button', { name: 'Save table as image' })).toHaveCount(1)

  await constraint_input(page).fill(THIRTEEN_LETTERS)
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('at most 12 distinct sentence letters')
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)
  await expect(page.getByRole('button', { name: 'Save table as image' })).toHaveCount(0)
})

test('solving again does not add a second Save table as image button', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A | true) = 1/2')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByRole('button', { name: 'Save table as image' })).toHaveCount(1)
})

test('Backspace at the start of the first row does not merge it into the second row', async ({ page }) => {
  await to_load(page)
  await constraint_input(page, 0).fill('Pr(A | true) = 1')
  await constraint_input(page, 0).press('End')
  await constraint_input(page, 0).press('Enter')
  await constraint_input(page, 1).fill('Pr(B | true) = 1')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)

  await constraint_input(page, 0).focus()
  await constraint_input(page, 0).evaluate((element) => element.setSelectionRange(0, 0))
  await constraint_input(page, 0).press('Backspace')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)
  await expect(constraint_input(page, 0)).toHaveValue('Pr(A | true) = 1')
  await expect(constraint_input(page, 1)).toHaveValue('Pr(B | true) = 1')

  // At the start of a later row it still joins onto the end of the row above.
  await constraint_input(page, 1).focus()
  await constraint_input(page, 1).evaluate((element) => element.setSelectionRange(0, 0))
  await constraint_input(page, 1).press('Backspace')
  await expect(constraint_input(page, 0)).toHaveValue('Pr(A | true) = 1Pr(B | true) = 1')
})

test('real variables are shown with the model, even without sentence letters', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('x^2 = 2 & x > 0')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByTestId(TestId.variable_table)).toBeVisible()
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1.4142')
  await expect(page.getByText('Evaluate model')).toBeVisible()

  await constraint_input(page).fill('Pr(A | true) = x & x = 1/3')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1')
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('3')

  // A negative rational used to be read back as 0.
  await constraint_input(page).fill('x = -1/2')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('-')
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('2')
})

test('an upper-case letter outside Pr(...) is a syntax error, not a variable', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A | true) > B')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)
  await expect(page.getByTestId(TestId.find_model)).toBeDisabled()
  await constraint_input(page).fill('Pr(A | true) > x')
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
})

test('large exact values are displayed without rounding', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('x = 12345678901234567891/100000000000000000000')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('12345678901234567891')

  await constraint_input(page).fill('Pr(A | true) = 12345678901234567891/100000000000000000000')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A | true)', 'Pr(~A | true)'])
  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 2)
  await expect(eval_block.splits[0].output).toContainText('12345678901234567891')
  await expect(eval_block.splits[1].output).toContainText('87654321098765432109')
})

test('a variable Z3 left unassigned can be evaluated', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A | true) = 1/2 & 0*x = 0')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
  await eval_block.splits[0].input.fill('x')
  await expect(eval_block.splits[0].output).toContainText('⟾')
  await expect(eval_block.splits[0].output).not.toContainText('Exception')
})

test('the evaluator marks a result that depends on an undefined term', async ({ page }) => {
  await to_load(page)
  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['x = 0', 'Pr(B | true) = 0', '(1 / x = 2) \\/ (1 = 1)'])
  await find_model(page, 'sat', DEFAULT_TIMEOUT)

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['(1 / x = 2) \\/ (1 = 1)', '1 / x != 2', '1 / x', 'Pr(~B | B) = 1'])
  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 4)
  // A comparison with a zero denominator is false; the disjunction is still true.
  await expect(eval_block.splits[0].output).toContainText('⊤')
  await expect(eval_block.splits[0].output).toContainText(Constants.UNDEFINED_TERM_NOTE)
  await expect(eval_block.splits[1].output).toContainText('⊥')
  await expect(eval_block.splits[1].output).toContainText(Constants.UNDEFINED_TERM_NOTE)
  await expect(eval_block.splits[2].output).toContainText(Constants.DIV0)
  // Conditioning on an abnormal event is defined in Popper's theory.
  await expect(eval_block.splits[3].output).toContainText('⊤')
  await expect(eval_block.splits[3].output).not.toContainText(Constants.UNDEFINED_TERM_NOTE)
})

// PopperSAT stops a single solver check after 1 second, whatever the Timeout
// is, so with the default Timeout that is the limit a hard problem reaches.
// (The message for the Timeout itself needs a 1-second Timeout, which races
// the on-screen countdown; src/ui.spec.ts and src/wrapped_solver.spec.ts cover it.)
test('reaching a time limit is reported as such', async ({ page }) => {
  await to_load(page)
  await set_block_input(page, TestId.generic_multi_input('constraints'), SUPER_LONG_SOLVE)
  const state = page.getByTestId(TestId.state_display_id)
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(state).toContainText(Constants.UNKNOWN, { timeout: DEFAULT_TIMEOUT })
  await expect(state).toContainText('limit of 1 second per check')
})

test('a cancel keeps its message when Z3 finishes reloading', async ({ page }) => {
  await to_load(page)
  await set_block_input(page, TestId.generic_multi_input('constraints'), SUPER_LONG_SOLVE)
  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)
  await cancel_solve(page, Constants.CANCEL_OVERRIDE_TIMEOUT_MS + 10 * 1000)

  // Z3 reloads after a cancel; the result on screen must survive that.
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await expect(page.getByTestId(TestId.state_display_id)).toContainText(Constants.CANCELLED)
})

test('many solves in one session keep working', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(5 * 60 * 1000)
  await to_load(page)
  await constraint_input(page).fill('Pr(A | true) = 1/2')
  const find = page.getByTestId(TestId.find_model)
  const state = page.getByTestId(TestId.state_display_id)
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  // One Z3 context per solver check used to exhaust Z3's memory after about 186 checks.
  for (let i = 0; i < 260; i++) {
    await find.click()
    await expect(state).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
  }
  await expect(page.locator('.global-error')).toBeHidden()
})
