export const DEFAULT_DEBOUNCE_MS = 150
export const CONSTRAINT_INPUT_PLACEHOLDER = 'Enter constraint'
export const BATCH_CONSTRAINT_INPUT_PLACEHOLDER = 'Enter constraints separated by newlines'
export const EVALUATOR_INPUT_PLACEHOLDER = 'Enter expression'
export const BATCH_EVALUATOR_INPUT_PLACEHOLDER = 'Enter expressions separated by newlines'
export const INFO_MESSAGE_EMPTY = 'ⓘ How?'
export const INFO_MESSAGE_ERROR = 'ⓘ Error!'
export const INFO_MESSAGE_OKAY = 'ⓘ'
export const FIND_MODEL_BUTTON_LABEL = 'Find Model'
export const CANCEL_BUTTON_LABEL = 'Cancel'
export const DEFAULT_MULTI_INPUT_MODE: 'Batch' | 'Multi' = 'Multi'
export const CONSTRAINT_INPUT_INSTRUCTIONS = `
To insert a [Constraint], type in one of:
- '[RealExpr] = [RealExpr]' for equality,
- '[RealExpr] ≠ [RealExpr]' or '[RealExpr] != [RealExpr]' for disequality,
- '[RealExpr] < [RealExpr]' for less than,
- '[RealExpr] > [RealExpr]' for greater than,
- '[RealExpr] ≤ [RealExpr]' or '[RealExpr] <= [RealExpr]' for less than or equal to,
- '[RealExpr] ≥ [RealExpr]' or '[RealExpr] >= [RealExpr]' for greater than or equal to,
- '~[Constraint]' or '![Constraint]' for negation ('-' also negates, but only a parenthesized constraint, as in '-(Pr(A | t) = 1)'; '-Pr(A | t) = 1' is arithmetic),
- '[Constraint] ∨ [Constraint]' or '[Constraint] \\/ [Constraint]' for disjunction (hint: the '∨' is NOT a v),
- '[Constraint] & [Constraint]' or '[Constraint] /\\ [Constraint]' for conjunction,
- '[Constraint] → [Constraint]', '[Constraint] -> [Constraint]', or '[Constraint] > [Constraint]' for conditional,
- '[Constraint] ↔ [Constraint]', '[Constraint] <-> [Constraint]', or '[Constraint] <> [Constraint]' for biconditional.

To insert a [RealExpr], type in one of:
- Any number (integer or decimal),
- A lower-case word such as 'x' for a real variable (its value is shown with the model),
- 'Pr([Sentence] | [Sentence])' for conditional probability,
- '-[RealExpr]' for negatives,
- '[RealExpr] + [RealExpr]' for addition,
- '[RealExpr] - [RealExpr]' for subtraction,
- '[RealExpr] * [RealExpr]' for multiplication,
- '[RealExpr] / [RealExpr]' for division,
- '[RealExpr]^[IntegerLiteral]' for exponentiation (absolute exponent at most 1024; a negative exponent, as in 'x^-2' or 'x^(-2)', requires a nonzero base).

To insert a [Sentence], type in one of:
- '⊤' or 'true' for truth (hint: the ⊤ is read as 'top', not 'tee'),
- '⊥' or 'false' for falsity,
- Any upper-case letter for propositional variable, optionally followed by an integer > 0,
- '~[Sentence]', '![Sentence]', or '-[Sentence]' for negation,
- '[Sentence] ∨ [Sentence]' or '[Sentence] \\/ [Sentence]' for disjunction (hint: the '∨' is NOT a v),
- '[Sentence] & [Sentence]' or '[Sentence] /\\ [Sentence]' for conjunction,
- '[Sentence] → [Sentence]', '[Sentence] -> [Sentence]', or '[Sentence] > [Sentence]' for conditional,
- '[Sentence] ↔ [Sentence]', '[Sentence] <-> [Sentence]', or '[Sentence] <> [Sentence]' for biconditional.

Logical precedence (tightest to loosest) is negation, conjunction, disjunction, conditional, then biconditional.
PopperSAT supports at most 12 distinct sentence letters (4,096 truth-table states).

Undefined terms: 'Pr(X | Y)' is always defined (it is 1 when Y is abnormal), so only a division by zero is undefined. A comparison containing an undefined term is false, so its negation with '~' is true.
`.trim()
export const CONSTRAINT_OR_REAL_EXPR_INPUT_INSTRUCTIONS = `
You can either insert a Constraint or a Real Expression.

${CONSTRAINT_INPUT_INSTRUCTIONS}
`.trim()

export const SAT = 'Constraints are SATisfiable!'
export const UNSAT = 'Constraints are UNSATisfiable!'
export const UNKNOWN = 'Unable to determine if constraints are satisfiable'
export const unknown_after_timeout = (seconds: number): string =>
  `${UNKNOWN}: the solver reached the ${seconds}-second time limit. Raise the Timeout to let it search longer.`
// PopperSAT also limits each single Z3 check (CHECK_TIME_LIMIT_MS in
// lps_solver.ts). Raising the Timeout does not lift that limit, so the message
// must not suggest it.
export const unknown_after_check_limit = (seconds: number, layers: number): string =>
  `${UNKNOWN}: the solver check with ${layers} ${layers === 1 ? 'layer' : 'layers'} reached PopperSAT's limit of ${seconds} ${seconds === 1 ? 'second' : 'seconds'} per check.`
export const CANCELLED = 'Solve was cancelled'
export const SEARCH = 'Searching for model satisfying constraints...'
export const CANCELLING = 'Cancelling...'

export const DIV0 = 'Division by zero!'
export const UNDEFINED_TERM_NOTE = '(a term is undefined in this model: zero denominator)'
export const NO_MODEL = 'No model to evaluate!'

export const CANCEL_OVERRIDE_TIMEOUT_MS = 5 * 1000
export const DEFAULT_SOLVE_TIMEOUT_MS = 1 * 1000 * 60
