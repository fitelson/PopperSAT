# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

PopperSAT is a decision procedure for checking satisfiability of constraints on **Popper probability functions**. Unlike Kolmogorov probability where P(A) is primitive, Popper functions have P(A|B) as the primitive—allowing conditioning on zero-probability events.

**Key semantic rule**: If ψ is "abnormal" (zero probability at all layers), then P(φ|ψ) = 1 for ALL φ.

**Important**: Changes are tracked in the `fitelson/PopperSAT` GitHub repository and production is manually deployed by uploading the built `dist/` folder to `fitelson.org`.

## Commands

```bash
npm run dev          # Start dev server at http://localhost:5173/
npm run build        # Compile TypeScript + bundle with Vite → dist/
npm run test         # Run Vitest + Chromium Playwright tests
npm run test-single  # Run Vitest with --allowOnly (for focused tests)
./node_modules/.bin/vitest run --no-file-parallelism   # Unit tests only (no server, no browser)
npm run copy-files   # Copy Z3 WASM files to public/ (required before build)
```

## Deployment

Live site: `https://fitelson.org/PopperSAT/dist/`

Build and deploy:

```bash
npm run build
rsync -av --delete --exclude='.DS_Store' dist/ fitelson.org:/home/fitelson/www/www/PopperSAT/dist/
```

## Browser/UI Testing Notes

In Codex, local browser testing may need escalation because the sandbox can block both localhost binding and Chromium startup:

1. Start the built app with Vite preview outside the sandbox if `listen EPERM` occurs:

```bash
npm run preview -- --host 127.0.0.1 --port 4173
```

2. Run Playwright from an escalated shell command rather than the sandboxed Node REPL if Chromium fails with a macOS Mach port permission error. Use Chromium/Chrome only for browser coverage.

3. For the zero-atom arithmetic regression, avoid shell-escaping the disjunction token directly. Build `\/` inside JS with `String.fromCharCode(92) + '/'`, then paste:

```text
x = 0
(1 = 1) \/ (1 / x = 2)
```

4. If batch input is hidden, click `Show Batch Input`; after `Parse`, wait for `[data-testid="find-model"]` to become enabled before clicking `Find Model`.

The expected UI result is SAT with `Popper model found`, but no `Show full conditional probability table`, no `Verify Popper's axioms`, and no `Save table as image` control. The model has a real variable, so the variables table (`x` = 0) and the evaluator are shown; a zero-atom model with no variables (`1 = 1`) shows neither.

5. Hard LPS inputs can freeze the browser if the solver is allowed to make unbounded repeated Z3/WASM calls on the main thread. Regression examples:

```text
Pr(C | true) = Pr(Q | P)
Pr(C | ~Q) = Pr(Q | P & ~Q)
Pr(C | ~P \/ Q) = Pr(Q | P & (~P \/ Q))
Pr(P & ~Q | true) > 0
Pr(P & (Q <> C) | true) < 1
```

```text
Pr(A | A \/ B) = Pr(B | A \/ B)
Pr(B | B \/ C) = Pr(C | B \/ C)
Pr(A | A \/ C) != Pr(C | A \/ C)
```

```text
Pr(A & B & C | D) != Pr(C | A & B & D) * Pr(B | A & D) * Pr(A | D)
```

The UI path should pass the configured timeout into `solveLPS`, yield between timed solver checks, and return `unknown` before repeated Z3 checks can exhaust WASM memory. Each Z3 check is limited to `CHECK_TIME_LIMIT_MS` (1 second) whatever the Timeout is; an `unknown` result carries `time_limit` (`'check'` or `'total'`), and the UI message says which limit was reached. The disjunctive-cycle case should decide `UNSAT` by zero-mass propagation before the timed-search guard is needed. The conditional chain-rule disequality should decide `UNSAT` by the theorem recognizer before entering LPS assignment search. These cases are covered by `src/popper.spec.ts` and `tests/simple.spec.js`.

## Architecture

### Core Algorithm: Lexicographic Probability Systems (LPS)

The solver uses multiple layers of probability measures (μ₁, ..., μ_K). For P(φ|ψ):
1. Find first layer k where μ_k(ψ) > 0
2. Return P(φ|ψ) = μ_k(φ∧ψ) / μ_k(ψ)
3. If no such layer exists, ψ is "abnormal" → return 1

Division-free Z3 encoding: Instead of `p = n/d`, uses `n = p · d` to avoid division constraints.

The main solver no longer eagerly enumerates every conditioning-event layer assignment. For each bounded layer count, it emits one stratified SMT problem: every `Pr(φ | ψ)` gets a fresh probability variable, and implications for each layer encode "if this is the first layer where ψ has positive mass, then μ_k(φ∧ψ) = p·μ_k(ψ)"; if ψ has zero mass at all layers, the variable is constrained to 1. Z3 chooses the layer/normality pattern, and `deriveLayerAssignmentFromValues` reconstructs the Popper model's event-to-layer map from the returned measures. The older assignment-specific encoder is retained for focused compatibility/tests but should not be used as the primary decision procedure.

### Type System

Three core AST types in `src/types.ts` using discriminated unions:
- **Sentence**: Propositional logic (atoms, ~, &, ∨, →, ↔)
- **RealExpr**: Real-valued expressions including `Pr(φ | ψ)` — no bare `Pr(A)` allowed
- **Constraint**: Boolean formulas with comparisons (=, ≠, <, ≤, >, ≥)

Key data types in `src/z3_integration.ts`:
- `Rational = {numer: bigint, denom: bigint}` — exact rational arithmetic
- `QuadraticSurd = {a, b: Rational, c: bigint}` — represents a + b√c
- `ExactNumber` — tagged union of rational, surd, or float

### Key Source Files

| File | Purpose |
|------|---------|
| `lps_solver.ts` | Main solving algorithm: layer assignments, SMTLIB generation |
| `popper.ts` | Popper utilities: propositions, axiom verification, model evaluation |
| `z3_integration.ts` | Z3 interface, exact arithmetic types, model extraction |
| `text_to_display.ts` | Main UI component, user interaction |
| `pr_sat.ts` | Truth table, AST builders, SMTLIB translation |
| `types.ts` | Core AST type definitions |
| `parser.ts` | User input parsing using Parsimmon |

### Important Types

```typescript
type Proposition = Set<number>  // Set of state indices where proposition is true
type PopperModel = {
  isAbnormal: (prop: Proposition) => boolean
  conditionalProbability: (phi: Proposition, psi: Proposition) => number | undefined
}
type LayerAssignment = Map<string, number>  // proposition key → layer (0 = abnormal)
```

### Solver Lifetime, Variables and Undefined Terms

- **One Z3 context per Z3 instance.** `WrappedSolver.get_context` creates it once and every check shares it (the LPS solver makes one check per layer bound). z3-solver never frees a context, and a context per check aborted Z3 with an out-of-memory error after about 186 checks. The solver object is `release()`d when a check ends. A cancel reloads Z3 exactly once and stops the old instance's threads; a Z3 abort also triggers a reload.
- **Real variables** are lower-case words (`/[a-z]+/`); an upper-case letter outside `Pr(...)` is a syntax error. In SMT-LIB they are `v_<name>` (`real_variable_id` in `pr_sat.ts`), so `and`, `or`, `true` cannot collide with builtins. `LPSModel.realVarValues` holds their values for arithmetic and `LPSModel.realVarAssignments` holds Z3's exact values for the variables table.
- **Model values** are read by `model_to_named_values` (`z3_integration.ts`): exact for rationals and quadratic irrationals (all integer arithmetic in BigInt), a `float` from Z3's decimal expansion for algebraic numbers of degree three or more, and an error if a value cannot be read. A value must never be replaced by a default.
- **Exponents** must be integer literals, checked when the line is parsed (`2^-3` and `2^(-3)` are both accepted). `checked_integer_exponent` caps nested powers for the solver and the evaluators.
- **Undefined terms.** `Pr(X | Y)` is total, so only a division by zero (or a negative power of zero) is undefined. The LPS encoding guards each comparison with its own denominators: a comparison with an undefined term is false, and its negation is true. The evaluators in `popper.ts` follow the same rule, and `hasUndefinedTerm` drives the note the evaluator shows.
- **Find Model** is enabled by one rule, `update_generate_button` in `text_to_display.ts`: Z3 ready, no search running, at least one constraint, every row parsed.

### Tests

- `src/wrapped_solver.spec.ts` exercises `solveLPS` with `WrappedSolver`, the solve path the app uses.
- `src/ui.spec.ts` runs the whole app with the real Z3 in jsdom (no server, no browser), in one page session.
- `tests/simple.spec.js` holds the Chromium tests; `tests/test_ids.ts` the test ids. The line that announces a model with sentence letters carries the `model-table` test id used by the shared family contracts.

## Technical Notes

- Z3 WebAssembly requires SharedArrayBuffer, which needs COEP/COOP headers (configured in vite.config.ts)
- Truth table generates 2^n states for n atomic sentences
- Conditional probability table shows 2^(2^n) × 2^(2^n) entries
- UI conditionally shows table/axiom verification based on problem size (n ≤ 2: both, n = 3: table only, n ≥ 4: neither)
