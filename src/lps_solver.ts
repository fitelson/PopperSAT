/**
 * Lexicographic Probability System (LPS) Solver for PopperSAT
 *
 * A Popper function is represented as an LPS: a sequence of probability measures
 * (μ₁, μ₂, ..., μ_K) where K is the number of layers.
 *
 * For conditional probability P(φ | ψ):
 * - Find the first layer k where μ_k(ψ) > 0 (ψ is "normal" at layer k)
 * - Then P(φ | ψ) = μ_k(φ ∧ ψ) / μ_k(ψ)
 * - If no such layer exists, ψ is "abnormal" and P(φ | ψ) = 1 for all φ
 *
 * Division-free encoding: Instead of p = n/d, we encode n = p * d
 * where d = μ_k(ψ), n = μ_k(φ ∧ ψ), and p is the probability value.
 */

import { checked_integer_exponent, literal_to_string, real_variable_id, TruthTable, variables_in_constraints } from "./pr_sat"
import { PrSat } from "./types"
import { Proposition, entails, conjoin, PopperModel } from "./popper"
import { WrappedSolver, WrappedSolverResult, PopperSolverAttempt, ExactNumber, EXACT_ZERO, EXACT_ONE, exactAdd, exactDiv, exactIsZero, exactToFloat, exactToString, exactFromRational, rationalFromInt, ModelAssignmentOutput } from "./z3_integration"

type RealExpr = PrSat['RealExpr']
type Constraint = PrSat['Constraint']

const debugLog = (..._args: unknown[]): void => { void _args }

/**
 * A layer assignment maps each conditioning event (as a proposition/set of states)
 * to the layer where it first has positive mass.
 *
 * Layer 0 means "abnormal" (zero mass at all layers).
 * Layers 1, 2, ..., K are the actual probability measure layers.
 */
export type LayerAssignment = Map<string, number>  // proposition key -> layer (0 = abnormal)

/**
 * Convert a Proposition (Set of state indices) to a string key for the LayerAssignment map.
 */
export function propositionKey(prop: Proposition): string {
  return Array.from(prop).sort((a, b) => a - b).join(',')
}

/**
 * Convert a string key back to a Proposition.
 */
export function keyToProposition(key: string): Proposition {
  if (key === '') return new Set<number>()
  return new Set(key.split(',').map(s => parseInt(s)))
}

/**
 * Extract all conditioning events (the "given" part of P(φ | ψ)) from constraints.
 * Returns a set of unique propositions (as DNFs/state sets).
 */
export function extractConditioningEvents(tt: TruthTable, constraints: Constraint[]): Proposition[] {
  const events = new Map<string, Proposition>()

  function processRealExpr(expr: RealExpr): void {
    if (expr.tag === 'given_probability') {
      // Convert the conditioning sentence to a proposition (set of states)
      const dnf = tt.compute_dnf(expr.given)
      const prop = new Set(dnf)
      const key = propositionKey(prop)
      if (!events.has(key)) {
        events.set(key, prop)
      }
      // Note: expr.arg is a Sentence, not a RealExpr, so no nested probabilities to process
    } else if (expr.tag === 'negative') {
      processRealExpr(expr.expr)
    } else if (expr.tag === 'plus' || expr.tag === 'minus' || expr.tag === 'multiply') {
      processRealExpr(expr.left)
      processRealExpr(expr.right)
    } else if (expr.tag === 'divide') {
      processRealExpr(expr.numerator)
      processRealExpr(expr.denominator)
    } else if (expr.tag === 'power') {
      processRealExpr(expr.base)
      processRealExpr(expr.exponent)
    }
    // literal, variable, state_variable_sum have no conditioning events
  }

  function processConstraint(c: Constraint): void {
    if (c.tag === 'negation') {
      processConstraint(c.constraint)
    } else if (c.tag === 'conjunction' || c.tag === 'disjunction') {
      processConstraint(c.left as Constraint)
      processConstraint(c.right as Constraint)
    } else if (c.tag === 'conditional' || c.tag === 'biconditional') {
      processConstraint(c.left as Constraint)
      processConstraint(c.right as Constraint)
    } else if (c.tag === 'equal' || c.tag === 'not_equal' || c.tag === 'less_than' ||
               c.tag === 'less_than_or_equal' || c.tag === 'greater_than' || c.tag === 'greater_than_or_equal') {
      // Comparison constraints have RealExpr on left and right
      processRealExpr(c.left)
      processRealExpr(c.right)
    }
  }

  for (const constraint of constraints) {
    processConstraint(constraint)
  }

  return Array.from(events.values())
}

/**
 * Some constraints force a proposition to have positive mass in the first layer.
 * For example, Pr(A | true) > 0 entails that A is normal at layer 1. Recording
 * that fact lets the layer enumerator skip impossible assignments before Z3 is
 * involved.
 */
export function deriveForcedLayerOneEvents(tt: TruthTable, constraints: Constraint[]): Map<string, Proposition> {
  const forced = new Map<string, Proposition>()
  const top = new Set(Array.from({ length: tt.n_states() }, (_, i) => i))
  const topKey = propositionKey(top)

  const literalValue = (expr: RealExpr): number | undefined => {
    if (expr.tag === 'literal') return expr.value
    if (expr.tag === 'negative' && expr.expr.tag === 'literal') return -expr.expr.value
    return undefined
  }

  const topConditionedArg = (expr: RealExpr): Proposition | undefined => {
    if (expr.tag !== 'given_probability') return undefined
    const given = new Set(tt.compute_dnf(expr.given))
    if (propositionKey(given) !== topKey) return undefined
    return new Set(tt.compute_dnf(expr.arg))
  }

  const force = (prop: Proposition): void => {
    forced.set(propositionKey(prop), prop)
  }

  const processComparison = (constraint: Constraint): void => {
    if (!(constraint.tag === 'equal' || constraint.tag === 'less_than' ||
          constraint.tag === 'less_than_or_equal' || constraint.tag === 'greater_than' ||
          constraint.tag === 'greater_than_or_equal')) {
      return
    }

    const leftProp = topConditionedArg(constraint.left)
    const rightProp = topConditionedArg(constraint.right)
    const leftLiteral = literalValue(constraint.left)
    const rightLiteral = literalValue(constraint.right)

    if (leftProp !== undefined && rightLiteral !== undefined) {
      if (constraint.tag === 'equal' && rightLiteral > 0) force(leftProp)
      if (constraint.tag === 'greater_than' && rightLiteral >= 0) force(leftProp)
      if (constraint.tag === 'greater_than_or_equal' && rightLiteral > 0) force(leftProp)
    }

    if (rightProp !== undefined && leftLiteral !== undefined) {
      if (constraint.tag === 'equal' && leftLiteral > 0) force(rightProp)
      if (constraint.tag === 'less_than' && leftLiteral >= 0) force(rightProp)
      if (constraint.tag === 'less_than_or_equal' && leftLiteral > 0) force(rightProp)
    }
  }

  const processConstraint = (constraint: Constraint): void => {
    if (constraint.tag === 'conjunction') {
      processConstraint(constraint.left as Constraint)
      processConstraint(constraint.right as Constraint)
    } else {
      processComparison(constraint)
    }
  }

  for (const constraint of constraints) {
    processConstraint(constraint)
  }

  return forced
}

/**
 * Generate all possible layer assignments for the given conditioning events.
 *
 * For K layers, each event can be assigned to layers 0 (abnormal), 1, 2, ..., K.
 * This generates (K+1)^n assignments where n is the number of events.
 *
 * Note: This can be optimized later with pruning, but for now we enumerate all.
 */
export function* generateLayerAssignments(
  events: Proposition[],
  maxLayers: number
): Generator<LayerAssignment> {
  const n = events.length
  const base = maxLayers + 1  // 0 through maxLayers inclusive
  const layerOrder = [1, 0, ...Array.from({ length: Math.max(0, maxLayers - 1) }, (_, i) => i + 2)]

  // Generate all combinations
  const total = Math.pow(base, n)

  for (let i = 0; i < total; i++) {
    const assignment = new Map<string, number>()
    let value = i

    for (let j = 0; j < n; j++) {
      const layer = layerOrder[value % base]
      value = Math.floor(value / base)
      const key = propositionKey(events[j])
      assignment.set(key, layer)
    }

    yield assignment
  }
}

/**
 * Check if a layer assignment is consistent with basic constraints:
 * - ⊥ (empty set) must be abnormal (layer 0)
 * - ⊤ (all states) must be normal at layer 1
 * - If ψ ⊆ φ and ψ is normal at layer k, then φ must also be normal at layer ≤ k
 */
export function isConsistentAssignment(
  tt: TruthTable,
  events: Proposition[],
  assignment: LayerAssignment,
  forcedLayerOneEvents: Map<string, Proposition> = new Map()
): boolean {
  const nStates = tt.n_states()

  for (const key of forcedLayerOneEvents.keys()) {
    if ((assignment.get(key) ?? 0) !== 1) {
      return false
    }
  }

  for (const event of events) {
    const key = propositionKey(event)
    const layer = assignment.get(key) ?? 0

    // ⊥ must be abnormal
    if (event.size === 0 && layer !== 0) {
      return false
    }

    // ⊤ must be normal at layer 1
    if (event.size === nStates && layer !== 1) {
      return false
    }

    // Subset consistency: if ψ ⊆ φ and ψ is normal, φ must be normal at same or earlier layer
    for (const other of events) {
      if (other === event) continue
      const otherKey = propositionKey(other)
      const otherLayer = assignment.get(otherKey) ?? 0

      // If event ⊆ other (event entails other)
      if (entails(event, other)) {
        // If event is normal at layer k, other must be normal at layer ≤ k
        if (layer > 0 && (otherLayer === 0 || otherLayer > layer)) {
          return false
        }
      }
    }
  }

  return true
}

type SameGivenEquality = {
  given: Proposition
  leftNumerator: Proposition
  rightNumerator: Proposition
}

function extractSameGivenEqualities(tt: TruthTable, constraints: Constraint[]): SameGivenEquality[] {
  const equalities: SameGivenEquality[] = []

  const processConstraint = (constraint: Constraint): void => {
    if (constraint.tag === 'conjunction') {
      processConstraint(constraint.left as Constraint)
      processConstraint(constraint.right as Constraint)
      return
    }

    if (constraint.tag !== 'equal') return
    if (constraint.left.tag !== 'given_probability') return
    if (constraint.right.tag !== 'given_probability') return

    const leftGiven = new Set(tt.compute_dnf(constraint.left.given))
    const rightGiven = new Set(tt.compute_dnf(constraint.right.given))
    if (propositionKey(leftGiven) !== propositionKey(rightGiven)) return

    const leftArg = new Set(tt.compute_dnf(constraint.left.arg))
    const rightArg = new Set(tt.compute_dnf(constraint.right.arg))

    equalities.push({
      given: leftGiven,
      leftNumerator: conjoin(leftArg, leftGiven),
      rightNumerator: conjoin(rightArg, leftGiven),
    })
  }

  for (const constraint of constraints) {
    processConstraint(constraint)
  }

  return equalities
}

function isCoveredByZeroProps(prop: Proposition, zeroProps: Proposition[]): boolean {
  for (const state of prop) {
    if (!zeroProps.some(zeroProp => zeroProp.has(state))) {
      return false
    }
  }
  return true
}

function addZeroPropIfNew(zeroProps: Proposition[], prop: Proposition): boolean {
  const key = propositionKey(prop)
  if (zeroProps.some(zeroProp => propositionKey(zeroProp) === key)) {
    return false
  }
  zeroProps.push(prop)
  return true
}

/**
 * Propagate simple zero-mass consequences before asking Z3. If an event first
 * becomes normal at layer k, every event assigned to a later layer has zero
 * mass at k. Equalities over the same conditioning event can then force more
 * numerator propositions to have zero mass. If that makes a normal conditioning
 * event itself zero at its assigned layer, the assignment is impossible.
 */
export function isSemanticallyConsistentAssignment(
  constraints: Constraint[],
  tt: TruthTable,
  events: Proposition[],
  assignment: LayerAssignment
): boolean {
  const sameGivenEqualities = extractSameGivenEqualities(tt, constraints)
  if (sameGivenEqualities.length === 0) {
    return true
  }

  const maxLayer = Math.max(1, ...Array.from(assignment.values()))

  for (let layer = 1; layer <= maxLayer; layer++) {
    const zeroProps: Proposition[] = [new Set<number>()]

    for (const event of events) {
      const eventLayer = assignment.get(propositionKey(event)) ?? 0
      if (eventLayer === 0 || eventLayer > layer) {
        addZeroPropIfNew(zeroProps, event)
      }
    }

    let changed = true
    while (changed) {
      changed = false

      for (const equality of sameGivenEqualities) {
        const givenLayer = assignment.get(propositionKey(equality.given)) ?? 0
        if (givenLayer !== layer) continue

        const leftZero = isCoveredByZeroProps(equality.leftNumerator, zeroProps)
        const rightZero = isCoveredByZeroProps(equality.rightNumerator, zeroProps)

        if (leftZero && !rightZero) {
          changed = addZeroPropIfNew(zeroProps, equality.rightNumerator) || changed
        }
        if (rightZero && !leftZero) {
          changed = addZeroPropIfNew(zeroProps, equality.leftNumerator) || changed
        }
      }
    }

    for (const event of events) {
      const eventLayer = assignment.get(propositionKey(event)) ?? 0
      if (eventLayer === layer && isCoveredByZeroProps(event, zeroProps)) {
        return false
      }
    }
  }

  return true
}

function propositionsEqual(left: Proposition, right: Proposition): boolean {
  return propositionKey(left) === propositionKey(right)
}

function realExprFactors(expr: RealExpr): RealExpr[] {
  if (expr.tag === 'multiply') {
    return [...realExprFactors(expr.left), ...realExprFactors(expr.right)]
  }
  return [expr]
}

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items]
  const result: T[][] = []

  for (let i = 0; i < items.length; i++) {
    const rest = [...items.slice(0, i), ...items.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([items[i], ...perm])
    }
  }

  return result
}

function isConditionalChainRuleIdentity(tt: TruthTable, left: RealExpr, right: RealExpr): boolean {
  if (left.tag !== 'given_probability') return false

  const factors = realExprFactors(right)
  if (factors.length === 0 || factors.length > 6) return false
  if (!factors.every(factor => factor.tag === 'given_probability')) return false

  const baseGiven = new Set(tt.compute_dnf(left.given))
  const targetArg = new Set(tt.compute_dnf(left.arg))
  const probabilityFactors = factors as Array<RealExpr & { tag: 'given_probability' }>

  for (const orderedFactors of permutations(probabilityFactors)) {
    let expectedGiven = new Set(baseGiven)
    let accumulatedArg: Proposition | undefined = undefined
    let matches = true

    for (const factor of orderedFactors) {
      const factorGiven = new Set(tt.compute_dnf(factor.given))
      if (!propositionsEqual(factorGiven, expectedGiven)) {
        matches = false
        break
      }

      const factorArg = new Set(tt.compute_dnf(factor.arg))
      accumulatedArg = accumulatedArg === undefined ? factorArg : conjoin(accumulatedArg, factorArg)
      expectedGiven = conjoin(expectedGiven, factorArg)
    }

    if (matches && accumulatedArg !== undefined && propositionsEqual(accumulatedArg, targetArg)) {
      return true
    }
  }

  return false
}

function constraintIsKnownUnsat(tt: TruthTable, constraint: Constraint): boolean {
  if (constraint.tag === 'conjunction') {
    return constraintIsKnownUnsat(tt, constraint.left as Constraint) ||
      constraintIsKnownUnsat(tt, constraint.right as Constraint)
  }

  if (constraint.tag === 'not_equal') {
    return isConditionalChainRuleIdentity(tt, constraint.left, constraint.right) ||
      isConditionalChainRuleIdentity(tt, constraint.right, constraint.left)
  }

  if (constraint.tag === 'negation' && constraint.constraint.tag === 'equal') {
    return isConditionalChainRuleIdentity(tt, constraint.constraint.left, constraint.constraint.right) ||
      isConditionalChainRuleIdentity(tt, constraint.constraint.right, constraint.constraint.left)
  }

  return false
}

/**
 * Result of the LPS solver.
 */
export type LPSSolverResult =
  | { status: 'sat', model: LPSModel }
  | { status: 'unsat' }
  // `reason` is Z3's own explanation, e.g. 'timeout'. `time_limit` is set when
  // a time limit is what stopped the search.
  | { status: 'unknown', reason?: string, time_limit?: LPSTimeLimit }
  | { status: 'error', message: string }

/**
 * Which time limit stopped an LPS search:
 * - 'total': the caller's timeout for the whole search was used up.
 * - 'check': one Z3 check reached CHECK_TIME_LIMIT_MS while the caller's
 *   timeout still had time left. `layers` is the layer bound of that check.
 */
export type LPSTimeLimit =
  | { scope: 'total' }
  | { scope: 'check', limit_ms: number, layers: number }

/** The longest a single Z3 check may run when the caller sets a timeout. */
export const CHECK_TIME_LIMIT_MS = 1000

/**
 * An LPS model containing the layer assignments and probability values.
 */
export type LPSModel = {
  /** Number of layers used */
  numLayers: number

  /** Layer assignment for each conditioning event */
  layerAssignment: LayerAssignment

  /** Probability values at each layer: layerValues[k][stateIndex] = μ_k(state) as exact number */
  layerValues: Map<number, Map<number, ExactNumber>>

  /**
   * Assignments for declared real variables, for arithmetic: exact for
   * rationals and quadratic irrationals, a float approximation otherwise.
   */
  realVarValues: Map<string, ExactNumber>

  /** Z3's own exact value of each declared real variable, for display. */
  realVarAssignments: Map<string, ModelAssignmentOutput>

  /** Get P(φ | ψ) as exact number (rational if possible, float for irrationals) */
  conditionalProbabilityExact: (phi: Proposition, psi: Proposition) => ExactNumber

  /** Get P(φ | ψ) as float (for backward compatibility) */
  conditionalProbability: (phi: Proposition, psi: Proposition) => number
}

/**
 * Create a PopperModel from an LPSModel for use in the UI.
 */
export function lpsModelToPopperModel(_tt: TruthTable, lpsModel: LPSModel): PopperModel {
  // Debug: log the model structure once
  debugLog('lpsModelToPopperModel: numLayers =', lpsModel.numLayers)
  debugLog('lpsModelToPopperModel: layerAssignment size =', lpsModel.layerAssignment.size)
  debugLog('lpsModelToPopperModel: layerValues size =', lpsModel.layerValues.size)
  for (const [k, layerMap] of lpsModel.layerValues.entries()) {
    debugLog(`  Layer ${k}: ${layerMap.size} entries`)
    for (const [state, val] of layerMap.entries()) {
      if (!exactIsZero(val)) {
        debugLog(`    state ${state} = ${exactToString(val)}`)
      }
    }
  }

  return {
    isAbnormal: (prop: Proposition) => {
      // A proposition is abnormal if it has zero mass at all layers
      // This is determined by checking if it's in the layer assignment as layer 0
      // or if it's ⊥ (empty set)
      if (prop.size === 0) return true

      const key = propositionKey(prop)
      const layer = lpsModel.layerAssignment.get(key)

      // If we have an explicit assignment, use it
      if (layer !== undefined) {
        return layer === 0
      }

      // Otherwise, compute based on layer values
      // A proposition is abnormal if μ_k(prop) = 0 for all k
      for (let k = 1; k <= lpsModel.numLayers; k++) {
        const layerVals = lpsModel.layerValues.get(k)
        if (layerVals) {
          let mass: ExactNumber = EXACT_ZERO
          for (const state of prop) {
            mass = exactAdd(mass, layerVals.get(state) ?? EXACT_ZERO)
          }
          if (!exactIsZero(mass)) return false
        }
      }
      return true
    },

    conditionalProbability: (phi: Proposition, psi: Proposition) => {
      debugLog(`PopperModel.conditionalProbability wrapper called`)
      return lpsModel.conditionalProbability(phi, psi)
    },

    conditionalProbabilityExact: (phi: Proposition, psi: Proposition) => {
      debugLog(`PopperModel.conditionalProbabilityExact wrapper called`)
      return lpsModel.conditionalProbabilityExact(phi, psi)
    },

    realVarValues: lpsModel.realVarValues
  }
}

/**
 * Placeholder: Create a stub LPS model for testing.
 * This will be replaced with the actual solver output.
 */
export function createStubLPSModel(tt: TruthTable): LPSModel {
  const nStates = tt.n_states()
  const layerValues = new Map<number, Map<number, ExactNumber>>()

  // Single layer with uniform distribution (as rationals 1/n)
  const layer1 = new Map<number, ExactNumber>()
  for (let i = 0; i < nStates; i++) {
    layer1.set(i, exactFromRational(rationalFromInt(1)))  // Will be normalized below
  }
  layerValues.set(1, layer1)

  // For stub, use simple float computation since uniform dist is easy
  const conditionalProbabilityExact = (phi: Proposition, psi: Proposition): ExactNumber => {
    // If psi is empty (⊥), it's abnormal -> return 1
    if (psi.size === 0) return EXACT_ONE

    // For uniform distribution: P(phi | psi) = |phi ∩ psi| / |psi|
    const intersection = conjoin(phi, psi)
    const psiSize = psi.size
    const intersectionSize = intersection.size

    if (psiSize === 0) return EXACT_ONE  // Abnormal

    // Return as exact rational
    return exactFromRational({
      numer: BigInt(intersectionSize),
      denom: BigInt(psiSize)
    })
  }

  return {
    numLayers: 1,
    layerAssignment: new Map(),
    layerValues,
    realVarValues: new Map(),
    realVarAssignments: new Map(),
    conditionalProbabilityExact,
    conditionalProbability: (phi: Proposition, psi: Proposition) => {
      return exactToFloat(conditionalProbabilityExact(phi, psi))
    }
  }
}

// ============================================================================
// Z3 Constraint Generation for LPS
// ============================================================================

/**
 * Generate the variable name for a state variable at a given layer.
 * Format: a_k_s where k is the layer (1-indexed) and s is the state (1-indexed for display)
 */
export function layerStateVarName(layer: number, stateIndex: number): string {
  return `a_${layer}_${stateIndex + 1}`
}

/**
 * Generate SMTLIB declarations for layer state variables.
 */
export function generateLayerVarDeclarations(numLayers: number, numStates: number): string[] {
  const lines: string[] = []
  lines.push('(set-logic QF_NRA)')

  for (let k = 1; k <= numLayers; k++) {
    for (let s = 0; s < numStates; s++) {
      lines.push(`(declare-const ${layerStateVarName(k, s)} Real)`)
    }
  }

  return lines
}

/**
 * Generate non-negativity constraints for all layer variables.
 */
export function generateNonNegativityConstraints(numLayers: number, numStates: number): string[] {
  const lines: string[] = []

  for (let k = 1; k <= numLayers; k++) {
    for (let s = 0; s < numStates; s++) {
      lines.push(`(assert (>= ${layerStateVarName(k, s)} 0))`)
    }
  }

  return lines
}

/**
 * Generate normalization constraint: sum of state vars at each layer = 1.
 */
export function generateNormalizationConstraints(numLayers: number, numStates: number): string[] {
  const lines: string[] = []

  for (let k = 1; k <= numLayers; k++) {
    const vars = Array.from({ length: numStates }, (_, s) => layerStateVarName(k, s))
    lines.push(`(assert (= (+ ${vars.join(' ')}) 1))`)
  }

  return lines
}

// User variables are declared as `v_<name>` (real_variable_id), so a name such
// as `and`, `or` or `true` cannot collide with an SMT-LIB builtin.
export function generateRealVarDeclarations(realVars: string[]): string[] {
  return [...new Set(realVars)].sort().map((id) => `(declare-const ${real_variable_id(id)} Real)`)
}

/**
 * Generate SMTLIB expression for the sum of state variables in a proposition at a given layer.
 */
export function propositionMassExpr(layer: number, prop: Proposition): string {
  if (prop.size === 0) {
    return '0'
  }
  const vars = Array.from(prop).map(s => layerStateVarName(layer, s))
  if (vars.length === 1) {
    return vars[0]
  }
  return `(+ ${vars.join(' ')})`
}

/**
 * Generate layer assignment constraints:
 * - For each event assigned to layer k > 0: μ_k(event) > 0
 * - For each event assigned to layer k > 1: μ_j(event) = 0 for j < k
 * - For events assigned to layer 0 (abnormal): μ_k(event) = 0 for all k
 */
export function generateLayerAssignmentConstraints(
  events: Proposition[],
  assignment: LayerAssignment,
  numLayers: number
): string[] {
  const lines: string[] = []

  for (const event of events) {
    const key = propositionKey(event)
    const layer = assignment.get(key) ?? 0

    if (layer === 0) {
      // Abnormal: zero mass at all layers
      for (let k = 1; k <= numLayers; k++) {
        lines.push(`(assert (= ${propositionMassExpr(k, event)} 0))`)
      }
    } else {
      // Normal at layer `layer`: positive mass at that layer
      lines.push(`(assert (> ${propositionMassExpr(layer, event)} 0))`)

      // Zero mass at all earlier layers
      for (let k = 1; k < layer; k++) {
        lines.push(`(assert (= ${propositionMassExpr(k, event)} 0))`)
      }
    }
  }

  return lines
}

/**
 * Transform a real expression to use division-free encoding.
 * P(φ | ψ) at layer k becomes: numerator_k / denominator_k
 * where numerator_k = μ_k(φ ∧ ψ) and denominator_k = μ_k(ψ)
 *
 * For the division-free encoding, we introduce fresh variables for each
 * conditional probability and add constraints: numerator = prob * denominator
 */
export function transformRealExprToSMTLIB(
  tt: TruthTable,
  expr: RealExpr,
  _events: Proposition[],  // Reserved for future use (e.g., caching)
  assignment: LayerAssignment,
  freshVarCounter: { count: number }
): { smtlib: string, extraConstraints: string[], guards: string[] } {
  const extras: string[] = []
  const guards: string[] = []

  const pow = (base: string, exponent: number): string => {
    if (exponent === 0) return '1'
    if (exponent === 1) return base
    const factors = Array.from({ length: exponent }, () => base)
    return `(* ${factors.join(' ')})`
  }

  function transform(e: RealExpr): string {
    if (e.tag === 'literal') {
      return literal_to_string(e)
    } else if (e.tag === 'variable') {
      return real_variable_id(e.id)
    } else if (e.tag === 'given_probability') {
      // P(arg | given)
      const argDnf = tt.compute_dnf(e.arg)
      const givenDnf = tt.compute_dnf(e.given)
      const argProp = new Set(argDnf)
      const givenProp = new Set(givenDnf)

      // Find the layer for the conditioning event
      const givenKey = propositionKey(givenProp)
      const layer = assignment.get(givenKey) ?? 0

      if (layer === 0) {
        // Abnormal conditioning: P(anything | abnormal) = 1
        return '1'
      }

      // Compute φ ∧ ψ
      const intersection = conjoin(argProp, givenProp)

      // Division-free encoding: introduce fresh variable p, constrain n = p * d
      const probVar = `_p${freshVarCounter.count++}`
      const numerator = propositionMassExpr(layer, intersection)
      const denominator = propositionMassExpr(layer, givenProp)

      extras.push(`(declare-const ${probVar} Real)`)
      extras.push(`(assert (>= ${probVar} 0))`)
      extras.push(`(assert (<= ${probVar} 1))`)
      extras.push(`(assert (= ${numerator} (* ${probVar} ${denominator})))`)

      return probVar
    } else if (e.tag === 'negative') {
      return `(- ${transform(e.expr)})`
    } else if (e.tag === 'plus') {
      return `(+ ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'minus') {
      return `(- ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'multiply') {
      return `(* ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'divide') {
      const numerator = transform(e.numerator)
      const denominator = transform(e.denominator)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ ${numerator} ${denominator})`
    } else if (e.tag === 'power') {
      const exponent = checked_integer_exponent(e.base, e.exponent)
      const base = transform(e.base)
      if (exponent >= 0) {
        return pow(base, exponent)
      }
      const denominator = pow(base, -exponent)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ 1 ${denominator})`
    } else if (e.tag === 'state_variable_sum') {
      // This shouldn't appear in user constraints, but handle it anyway
      const vars = e.indices.map(s => layerStateVarName(1, s))
      if (vars.length === 0) return '0'
      if (vars.length === 1) return vars[0]
      return `(+ ${vars.join(' ')})`
    }
    throw new Error(`Unknown RealExpr tag: ${(e as any).tag}`)
  }

  return { smtlib: transform(expr), extraConstraints: extras, guards }
}

/**
 * Transform a constraint to SMTLIB with division-free encoding.
 */
export function transformConstraintToSMTLIB(
  tt: TruthTable,
  constraint: Constraint,
  events: Proposition[],
  assignment: LayerAssignment,
  freshVarCounter: { count: number }
): { smtlib: string, extraConstraints: string[] } {
  const allExtras: string[] = []

  function transform(c: Constraint): string {
    if (c.tag === 'negation') {
      return `(not ${transform(c.constraint)})`
    } else if (c.tag === 'conjunction') {
      return `(and ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'disjunction') {
      return `(or ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'conditional') {
      return `(=> ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'biconditional') {
      return `(= ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'equal' || c.tag === 'not_equal' || c.tag === 'less_than' ||
               c.tag === 'less_than_or_equal' || c.tag === 'greater_than' || c.tag === 'greater_than_or_equal') {
      // Comparison constraint - left and right are RealExpr
      const { smtlib: leftSmt, extraConstraints: leftExtras, guards: leftGuards } = transformRealExprToSMTLIB(tt, c.left, events, assignment, freshVarCounter)
      const { smtlib: rightSmt, extraConstraints: rightExtras, guards: rightGuards } = transformRealExprToSMTLIB(tt, c.right, events, assignment, freshVarCounter)
      allExtras.push(...leftExtras, ...rightExtras)

      const opMap: Record<string, string> = {
        'equal': '=',
        'not_equal': 'distinct',
        'less_than': '<',
        'less_than_or_equal': '<=',
        'greater_than': '>',
        'greater_than_or_equal': '>='
      }
      const op = opMap[c.tag]

      const comparison = c.tag === 'not_equal'
        ? `(not (= ${leftSmt} ${rightSmt}))`
        : `(${op} ${leftSmt} ${rightSmt})`
      const guards = [...leftGuards, ...rightGuards]
      return guards.length === 0 ? comparison : `(and ${guards.join(' ')} ${comparison})`
    }
    throw new Error(`Unknown constraint tag: ${(c as any).tag}`)
  }

  return { smtlib: transform(constraint), extraConstraints: allExtras }
}

function smtAnd(terms: string[]): string {
  if (terms.length === 0) return 'true'
  if (terms.length === 1) return terms[0]
  return `(and ${terms.join(' ')})`
}

/**
 * Transform a real expression using a stratified LPS encoding. Instead of
 * pre-choosing the first positive layer for each conditioning event, this
 * emits implications for every layer and lets Z3 choose the stratification.
 */
export function transformRealExprToStratifiedSMTLIB(
  tt: TruthTable,
  expr: RealExpr,
  numLayers: number,
  freshVarCounter: { count: number }
): { smtlib: string, extraConstraints: string[], guards: string[] } {
  const extras: string[] = []
  const guards: string[] = []

  const pow = (base: string, exponent: number): string => {
    if (exponent === 0) return '1'
    if (exponent === 1) return base
    const factors = Array.from({ length: exponent }, () => base)
    return `(* ${factors.join(' ')})`
  }

  function transform(e: RealExpr): string {
    if (e.tag === 'literal') {
      return literal_to_string(e)
    } else if (e.tag === 'variable') {
      return real_variable_id(e.id)
    } else if (e.tag === 'given_probability') {
      const argProp = new Set(tt.compute_dnf(e.arg))
      const givenProp = new Set(tt.compute_dnf(e.given))
      const intersection = conjoin(argProp, givenProp)
      const probVar = `_p${freshVarCounter.count++}`

      extras.push(`(declare-const ${probVar} Real)`)
      extras.push(`(assert (>= ${probVar} 0))`)
      extras.push(`(assert (<= ${probVar} 1))`)

      const zeroBefore: string[] = []
      for (let layer = 1; layer <= numLayers; layer++) {
        const denominator = propositionMassExpr(layer, givenProp)
        const numerator = propositionMassExpr(layer, intersection)
        const firstPositiveAtLayer = smtAnd([...zeroBefore, `(> ${denominator} 0)`])
        extras.push(`(assert (=> ${firstPositiveAtLayer} (= ${numerator} (* ${probVar} ${denominator}))))`)
        zeroBefore.push(`(= ${denominator} 0)`)
      }

      extras.push(`(assert (=> ${smtAnd(zeroBefore)} (= ${probVar} 1)))`)

      return probVar
    } else if (e.tag === 'negative') {
      return `(- ${transform(e.expr)})`
    } else if (e.tag === 'plus') {
      return `(+ ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'minus') {
      return `(- ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'multiply') {
      return `(* ${transform(e.left)} ${transform(e.right)})`
    } else if (e.tag === 'divide') {
      const numerator = transform(e.numerator)
      const denominator = transform(e.denominator)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ ${numerator} ${denominator})`
    } else if (e.tag === 'power') {
      const exponent = checked_integer_exponent(e.base, e.exponent)
      const base = transform(e.base)
      if (exponent >= 0) {
        return pow(base, exponent)
      }
      const denominator = pow(base, -exponent)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ 1 ${denominator})`
    } else if (e.tag === 'state_variable_sum') {
      const vars = e.indices.map(s => layerStateVarName(1, s))
      if (vars.length === 0) return '0'
      if (vars.length === 1) return vars[0]
      return `(+ ${vars.join(' ')})`
    }
    throw new Error(`Unknown RealExpr tag: ${(e as any).tag}`)
  }

  return { smtlib: transform(expr), extraConstraints: extras, guards }
}

export function transformConstraintToStratifiedSMTLIB(
  tt: TruthTable,
  constraint: Constraint,
  numLayers: number,
  freshVarCounter: { count: number }
): { smtlib: string, extraConstraints: string[] } {
  const allExtras: string[] = []

  function transform(c: Constraint): string {
    if (c.tag === 'negation') {
      return `(not ${transform(c.constraint)})`
    } else if (c.tag === 'conjunction') {
      return `(and ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'disjunction') {
      return `(or ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'conditional') {
      return `(=> ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'biconditional') {
      return `(= ${transform(c.left as Constraint)} ${transform(c.right as Constraint)})`
    } else if (c.tag === 'equal' || c.tag === 'not_equal' || c.tag === 'less_than' ||
               c.tag === 'less_than_or_equal' || c.tag === 'greater_than' || c.tag === 'greater_than_or_equal') {
      const { smtlib: leftSmt, extraConstraints: leftExtras, guards: leftGuards } =
        transformRealExprToStratifiedSMTLIB(tt, c.left, numLayers, freshVarCounter)
      const { smtlib: rightSmt, extraConstraints: rightExtras, guards: rightGuards } =
        transformRealExprToStratifiedSMTLIB(tt, c.right, numLayers, freshVarCounter)
      allExtras.push(...leftExtras, ...rightExtras)

      const opMap: Record<string, string> = {
        'equal': '=',
        'not_equal': 'distinct',
        'less_than': '<',
        'less_than_or_equal': '<=',
        'greater_than': '>',
        'greater_than_or_equal': '>='
      }
      const op = opMap[c.tag]

      const comparison = c.tag === 'not_equal'
        ? `(not (= ${leftSmt} ${rightSmt}))`
        : `(${op} ${leftSmt} ${rightSmt})`
      const guards = [...leftGuards, ...rightGuards]
      return guards.length === 0 ? comparison : `(and ${guards.join(' ')} ${comparison})`
    }
    throw new Error(`Unknown constraint tag: ${(c as any).tag}`)
  }

  return { smtlib: transform(constraint), extraConstraints: allExtras }
}

export type LPSPartition = {
  buckets: number[][]
  stateToBucket: number[]
}

/**
 * Coarsest distinguishing partition of the 2^N states across every proposition
 * occurring in the constraints. States in the same bucket are indistinguishable
 * on every Pr(phi | psi), so every LPS layer needs only one unknown per bucket.
 */
export function buildLPSPartition(tt: TruthTable, constraints: Constraint[]): LPSPartition {
  const numStates = tt.n_states()
  const props: Proposition[] = []

  const visitReal = (e: RealExpr): void => {
    if (e.tag === 'given_probability') {
      const argProp = new Set(tt.compute_dnf(e.arg))
      const givenProp = new Set(tt.compute_dnf(e.given))
      props.push(givenProp)
      props.push(conjoin(argProp, givenProp))
    } else if (e.tag === 'state_variable_sum') {
      props.push(new Set(e.indices))
    } else if (e.tag === 'negative') {
      visitReal(e.expr)
    } else if (e.tag === 'plus' || e.tag === 'minus' || e.tag === 'multiply') {
      visitReal(e.left)
      visitReal(e.right)
    } else if (e.tag === 'divide') {
      visitReal(e.numerator)
      visitReal(e.denominator)
    } else if (e.tag === 'power') {
      visitReal(e.base)
      visitReal(e.exponent)
    }
  }

  const visitConstraint = (c: Constraint): void => {
    if (c.tag === 'negation') {
      visitConstraint(c.constraint)
    } else if (c.tag === 'conjunction' || c.tag === 'disjunction' || c.tag === 'conditional' || c.tag === 'biconditional') {
      visitConstraint(c.left as Constraint)
      visitConstraint(c.right as Constraint)
    } else {
      visitReal(c.left)
      visitReal(c.right)
    }
  }

  constraints.forEach(visitConstraint)

  const sigMap = new Map<string, number>()
  const buckets: number[][] = []
  const stateToBucket = new Array<number>(numStates)
  for (let s = 0; s < numStates; s++) {
    const sig = props.map(p => p.has(s) ? '1' : '0').join('')
    let bi = sigMap.get(sig)
    if (bi === undefined) {
      bi = buckets.length
      sigMap.set(sig, bi)
      buckets.push([])
    }
    buckets[bi].push(s)
    stateToBucket[s] = bi
  }

  return { buckets, stateToBucket }
}

const isLraConstExpr = (e: RealExpr): boolean => {
  if (e.tag === 'literal') return true
  if (e.tag === 'negative') return isLraConstExpr(e.expr)
  if (e.tag === 'divide') return isLraConstExpr(e.numerator) && e.denominator.tag === 'literal' && e.denominator.value !== 0
  return false
}

const linearDegreeForLPS = (e: RealExpr): number | undefined => {
  if (e.tag === 'literal') return 0
  if (e.tag === 'variable' || e.tag === 'given_probability' || e.tag === 'state_variable_sum') return 1
  if (e.tag === 'negative') return linearDegreeForLPS(e.expr)
  if (e.tag === 'plus' || e.tag === 'minus') {
    const l = linearDegreeForLPS(e.left), r = linearDegreeForLPS(e.right)
    return l === undefined || r === undefined ? undefined : Math.max(l, r)
  }
  if (e.tag === 'multiply') {
    const l = linearDegreeForLPS(e.left), r = linearDegreeForLPS(e.right)
    if (l === undefined || r === undefined || l + r > 1) return undefined
    if (l === 0 && !isLraConstExpr(e.left)) return undefined
    if (r === 0 && !isLraConstExpr(e.right)) return undefined
    return l + r
  }
  if (e.tag === 'divide') {
    const l = linearDegreeForLPS(e.numerator)
    return l !== undefined && isLraConstExpr(e.denominator) && !(e.denominator.tag === 'literal' && e.denominator.value === 0) ? l : undefined
  }
  if (e.tag === 'power') {
    const b = linearDegreeForLPS(e.base)
    const k = e.exponent.tag === 'literal' ? e.exponent.value : NaN
    if (b === undefined || !Number.isInteger(k) || k < 0) return undefined
    return b * k <= 1 ? b * k : undefined
  }
  return undefined
}

const constraintIsLinearForLPS = (c: Constraint): boolean => {
  if (c.tag === 'negation') return constraintIsLinearForLPS(c.constraint)
  if (c.tag === 'conjunction' || c.tag === 'disjunction' || c.tag === 'conditional' || c.tag === 'biconditional') {
    return constraintIsLinearForLPS(c.left as Constraint) && constraintIsLinearForLPS(c.right as Constraint)
  }
  const l = linearDegreeForLPS(c.left), r = linearDegreeForLPS(c.right)
  return l !== undefined && r !== undefined && l <= 1 && r <= 1
}

export function generateReducedStratifiedSMTLIB(
  tt: TruthTable,
  constraints: Constraint[],
  numLayers: number,
  partition: LPSPartition,
): { smtlib: string, isLinear: boolean } {
  const numBuckets = partition.buckets.length
  const bucketVar = (layer: number, bi: number): string => `a_${layer}_${bi + 1}`

  const propToBuckets = (prop: Proposition): number[] => {
    const hit = new Set<number>()
    for (const s of prop) hit.add(partition.stateToBucket[s])
    return Array.from(hit).sort((a, b) => a - b)
  }

  const bucketMassExpr = (layer: number, bucketIndices: number[]): string => {
    if (bucketIndices.length === 0) return '0'
    if (bucketIndices.length === numBuckets) return '1'
    if (bucketIndices.length === 1) return bucketVar(layer, bucketIndices[0])
    return `(+ ${bucketIndices.map(bi => bucketVar(layer, bi)).join(' ')})`
  }

  const extras: string[] = []
  const probVarCache = new Map<string, string>()
  let freshCount = 0
  let usedConditionalVar = false

  const pow = (base: string, exponent: number): string => {
    if (exponent === 0) return '1'
    if (exponent === 1) return base
    return `(* ${Array.from({ length: exponent }, () => base).join(' ')})`
  }

  const transformReal = (e: RealExpr, guards: string[]): string => {
    if (e.tag === 'literal') return literal_to_string(e)
    if (e.tag === 'variable') return real_variable_id(e.id)
    if (e.tag === 'given_probability') {
      const argProp = new Set(tt.compute_dnf(e.arg))
      const givenProp = new Set(tt.compute_dnf(e.given))
      const intersection = conjoin(argProp, givenProp)
      const givenBuckets = propToBuckets(givenProp)
      const interBuckets = propToBuckets(intersection)

      // Exact algebraic simplifications before emitting any nonlinear variable:
      if (givenBuckets.length === 0) return '1'
      if (interBuckets.length === givenBuckets.length) return '1'
      // Unconditional Pr(phi | top) is ALWAYS normal at layer 1 with mass 1!
      // For a compound sum of buckets, bind one cached linear alias variable
      // so nonlinear constraints stay in compact term coordinates (and linear
      // problems still stay pure QF_LRA).
      if (givenBuckets.length === numBuckets) {
        if (interBuckets.length <= 1) return bucketMassExpr(1, interBuckets)
        const cacheKey = `${interBuckets.join(',')}|top`
        const cached = probVarCache.get(cacheKey)
        if (cached !== undefined) return cached
        const probVar = `_p${freshCount++}`
        probVarCache.set(cacheKey, probVar)
        extras.push(`(declare-const ${probVar} Real)`)
        extras.push(`(assert (= ${probVar} ${bucketMassExpr(1, interBuckets)}))`)
        return probVar
      }

      const cacheKey = `${interBuckets.join(',')}|${givenBuckets.join(',')}`
      const cached = probVarCache.get(cacheKey)
      if (cached !== undefined) return cached

      usedConditionalVar = true
      const probVar = `_p${freshCount++}`
      probVarCache.set(cacheKey, probVar)

      extras.push(`(declare-const ${probVar} Real)`)
      extras.push(`(assert (>= ${probVar} 0))`)
      extras.push(`(assert (<= ${probVar} 1))`)

      const zeroBefore: string[] = []
      for (let layer = 1; layer <= numLayers; layer++) {
        const denominator = bucketMassExpr(layer, givenBuckets)
        const numerator = bucketMassExpr(layer, interBuckets)
        const firstPositiveAtLayer = smtAnd([...zeroBefore, `(> ${denominator} 0)`])
        extras.push(`(assert (=> ${firstPositiveAtLayer} (= ${numerator} (* ${probVar} ${denominator}))))`)
        zeroBefore.push(`(= ${denominator} 0)`)
      }
      extras.push(`(assert (=> ${smtAnd(zeroBefore)} (= ${probVar} 1)))`)

      return probVar
    }
    if (e.tag === 'negative') return `(- ${transformReal(e.expr, guards)})`
    if (e.tag === 'plus') return `(+ ${transformReal(e.left, guards)} ${transformReal(e.right, guards)})`
    if (e.tag === 'minus') return `(- ${transformReal(e.left, guards)} ${transformReal(e.right, guards)})`
    if (e.tag === 'multiply') return `(* ${transformReal(e.left, guards)} ${transformReal(e.right, guards)})`
    if (e.tag === 'divide') {
      const numerator = transformReal(e.numerator, guards)
      const denominator = transformReal(e.denominator, guards)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ ${numerator} ${denominator})`
    }
    if (e.tag === 'power') {
      const exponent = checked_integer_exponent(e.base, e.exponent)
      const base = transformReal(e.base, guards)
      if (exponent >= 0) return pow(base, exponent)
      const denominator = pow(base, -exponent)
      guards.push(`(not (= ${denominator} 0))`)
      return `(/ 1 ${denominator})`
    }
    if (e.tag === 'state_variable_sum') {
      return bucketMassExpr(1, propToBuckets(new Set(e.indices)))
    }
    throw new Error(`Unknown RealExpr tag: ${(e as any).tag}`)
  }

  const transformConstraint = (c: Constraint): string => {
    if (c.tag === 'negation') return `(not ${transformConstraint(c.constraint)})`
    if (c.tag === 'conjunction') return `(and ${transformConstraint(c.left as Constraint)} ${transformConstraint(c.right as Constraint)})`
    if (c.tag === 'disjunction') return `(or ${transformConstraint(c.left as Constraint)} ${transformConstraint(c.right as Constraint)})`
    if (c.tag === 'conditional') return `(=> ${transformConstraint(c.left as Constraint)} ${transformConstraint(c.right as Constraint)})`
    if (c.tag === 'biconditional') return `(= ${transformConstraint(c.left as Constraint)} ${transformConstraint(c.right as Constraint)})`
    const guards: string[] = []
    const leftSmt = transformReal(c.left, guards)
    const rightSmt = transformReal(c.right, guards)
    const opMap: Record<string, string> = {
      equal: '=',
      not_equal: 'distinct',
      less_than: '<',
      less_than_or_equal: '<=',
      greater_than: '>',
      greater_than_or_equal: '>=',
    }
    const comparison = c.tag === 'not_equal'
      ? `(not (= ${leftSmt} ${rightSmt}))`
      : `(${opMap[c.tag]} ${leftSmt} ${rightSmt})`
    return guards.length === 0 ? comparison : `(and ${guards.join(' ')} ${comparison})`
  }

  const bodyAssertions = constraints.map(c => `(assert ${transformConstraint(c)})`)
  const isLinear = !usedConditionalVar && constraints.every(constraintIsLinearForLPS)
  const lines: string[] = [`(set-logic ${isLinear ? 'QF_LRA' : 'QF_NRA'})`]
  for (let k = 1; k <= numLayers; k++) {
    for (let bi = 0; bi < numBuckets; bi++) {
      lines.push(`(declare-const ${bucketVar(k, bi)} Real)`)
    }
  }
  lines.push(...generateRealVarDeclarations(variables_in_constraints(constraints).real))
  for (let k = 1; k <= numLayers; k++) {
    for (let bi = 0; bi < numBuckets; bi++) {
      lines.push(`(assert (>= ${bucketVar(k, bi)} 0))`)
    }
  }
  for (let k = 1; k <= numLayers; k++) {
    const vars = Array.from({ length: numBuckets }, (_, bi) => bucketVar(k, bi))
    lines.push(vars.length === 1 ? `(assert (= ${vars[0]} 1))` : `(assert (= (+ ${vars.join(' ')}) 1))`)
  }
  lines.push(...extras)
  lines.push(...bodyAssertions)

  return { smtlib: lines.join('\n'), isLinear }
}

export function generateStratifiedSMTLIB(
  tt: TruthTable,
  constraints: Constraint[],
  numLayers: number
): string {
  const lines: string[] = []
  const numStates = tt.n_states()

  lines.push(...generateLayerVarDeclarations(numLayers, numStates))
  lines.push(...generateRealVarDeclarations(variables_in_constraints(constraints).real))
  lines.push(...generateNonNegativityConstraints(numLayers, numStates))
  lines.push(...generateNormalizationConstraints(numLayers, numStates))

  const freshVarCounter = { count: 0 }
  for (const constraint of constraints) {
    const { smtlib, extraConstraints } = transformConstraintToStratifiedSMTLIB(tt, constraint, numLayers, freshVarCounter)
    lines.push(...extraConstraints)
    lines.push(`(assert ${smtlib})`)
  }

  return lines.join('\n')
}

export function deriveLayerAssignmentFromValues(
  events: Proposition[],
  layerValues: Map<number, Map<number, ExactNumber>>,
  numLayers: number
): LayerAssignment {
  const assignment: LayerAssignment = new Map()

  for (const event of events) {
    let assignedLayer = 0

    for (let layer = 1; layer <= numLayers; layer++) {
      const layerMap = layerValues.get(layer)
      if (!layerMap) continue

      let mass: ExactNumber = EXACT_ZERO
      for (const state of event) {
        mass = exactAdd(mass, layerMap.get(state) ?? EXACT_ZERO)
      }

      if (!exactIsZero(mass)) {
        assignedLayer = layer
        break
      }
    }

    assignment.set(propositionKey(event), assignedLayer)
  }

  return assignment
}

/**
 * Generate complete SMTLIB input for a given layer assignment.
 */
export function generateSMTLIBForAssignment(
  tt: TruthTable,
  constraints: Constraint[],
  events: Proposition[],
  assignment: LayerAssignment,
  numLayers: number
): string {
  const lines: string[] = []
  const numStates = tt.n_states()

  // Declarations
  lines.push(...generateLayerVarDeclarations(numLayers, numStates))
  lines.push(...generateRealVarDeclarations(variables_in_constraints(constraints).real))

  // Basic constraints
  lines.push(...generateNonNegativityConstraints(numLayers, numStates))
  lines.push(...generateNormalizationConstraints(numLayers, numStates))

  // Layer assignment constraints
  lines.push(...generateLayerAssignmentConstraints(events, assignment, numLayers))

  // Transform user constraints
  const freshVarCounter = { count: 0 }
  for (const constraint of constraints) {
    const { smtlib, extraConstraints } = transformConstraintToSMTLIB(tt, constraint, events, assignment, freshVarCounter)
    lines.push(...extraConstraints)
    lines.push(`(assert ${smtlib})`)
  }

  // Note: We don't include (check-sat) and (get-model) here because
  // WrappedSolver.solve() calls solver.check() and solver.model() directly.
  // Including them could cause issues with Z3's state.

  return lines.join('\n')
}

// ============================================================================
// Main LPS Solver
// ============================================================================

/**
 * Parse layer variable values from Z3 model output.
 * Variable names are in format: a_k_s where k is layer (1-indexed), s is state (1-indexed)
 */
export function parseLayerValuesFromAssignments(
  assignments: Record<string, number>,
  numLayers: number,
  _numStates: number  // Reserved for validation
): Map<number, Map<number, number>> {
  const layerValues = new Map<number, Map<number, number>>()

  for (let k = 1; k <= numLayers; k++) {
    layerValues.set(k, new Map<number, number>())
  }

  for (const [varName, value] of Object.entries(assignments)) {
    // Parse variable name: a_k_s
    const match = varName.match(/^a_(\d+)_(\d+)$/)
    if (match) {
      const layer = parseInt(match[1])
      const stateIndex = parseInt(match[2]) - 1  // Convert back to 0-indexed
      const layerMap = layerValues.get(layer)
      if (layerMap) {
        layerMap.set(stateIndex, value)
      }
    }
  }

  return layerValues
}

/**
 * Build an LPSModel from Z3 solver result.
 * Uses exact arithmetic for conditional probability computation.
 * Stays rational when all inputs are rational, falls back to float for irrationals.
 */
export function buildLPSModelFromResult(
  _tt: TruthTable,  // Reserved for future use
  assignment: LayerAssignment,
  layerValues: Map<number, Map<number, ExactNumber>>,
  numLayers: number,
  realVarValues: Map<string, ExactNumber> = new Map(),
  realVarAssignments: Map<string, ModelAssignmentOutput> = new Map()
): LPSModel {
  // The main function that computes P(φ|ψ) as an exact number
  const conditionalProbabilityExact = (phi: Proposition, psi: Proposition): ExactNumber => {
    const phiArr = Array.from(phi).sort().join(',')
    const psiArr = Array.from(psi).sort().join(',')

    // Debug: log every call
    debugLog(`LPSModel.conditionalProbabilityExact(phi={${phiArr}}, psi={${psiArr}})`)

    // If psi is empty (⊥), it's abnormal -> return 1
    if (psi.size === 0) {
      debugLog(`  -> returning 1 (psi is empty)`)
      return EXACT_ONE
    }

    // Find the layer for psi
    const psiKey = propositionKey(psi)
    const layer = assignment.get(psiKey)
    debugLog(`  psiKey=${psiKey}, layer from assignment=${layer}`)

    // If psi is abnormal (layer 0 or not found with zero mass), return 1
    if (layer === 0) {
      debugLog(`  -> returning 1 (layer === 0)`)
      return EXACT_ONE
    }

    // Find first layer where psi has positive mass
    let psiLayer = layer
    if (psiLayer === undefined) {
      debugLog(`  psiLayer undefined, searching layer values...`)
      // Not in assignment, compute from layer values
      for (let k = 1; k <= numLayers; k++) {
        const layerVals = layerValues.get(k)
        debugLog(`    layer ${k}: layerVals exists=${!!layerVals}`)
        if (layerVals) {
          let mass: ExactNumber = EXACT_ZERO
          for (const state of psi) {
            const stateVal = layerVals.get(state) ?? EXACT_ZERO
            debugLog(`      state ${state}: val=${exactToString(stateVal)}`)
            mass = exactAdd(mass, stateVal)
          }
          debugLog(`    layer ${k} total mass=${exactToString(mass)}`)
          if (!exactIsZero(mass)) {
            psiLayer = k
            break
          }
        }
      }
    }

    debugLog(`  final psiLayer=${psiLayer}`)

    if (psiLayer === undefined) {
      debugLog(`  -> returning 1 (psiLayer undefined after search)`)
      return EXACT_ONE  // Abnormal
    }

    // Compute P(phi | psi) = μ_k(phi ∩ psi) / μ_k(psi)
    const intersection = conjoin(phi, psi)
    const layerVals = layerValues.get(psiLayer)

    if (!layerVals) {
      debugLog(`  -> returning 1 (layerVals not found for psiLayer)`)
      return EXACT_ONE  // Shouldn't happen
    }

    let psiMass: ExactNumber = EXACT_ZERO
    for (const state of psi) {
      psiMass = exactAdd(psiMass, layerVals.get(state) ?? EXACT_ZERO)
    }

    if (exactIsZero(psiMass)) {
      debugLog(`  -> returning 1 (psiMass === 0)`)
      return EXACT_ONE  // Abnormal at this layer
    }

    let intersectionMass: ExactNumber = EXACT_ZERO
    for (const state of intersection) {
      intersectionMass = exactAdd(intersectionMass, layerVals.get(state) ?? EXACT_ZERO)
    }

    const result = exactDiv(intersectionMass, psiMass)
    debugLog(`  intersection={${Array.from(intersection).join(',')}}, psiMass=${exactToString(psiMass)}, intersectionMass=${exactToString(intersectionMass)}`)
    debugLog(`  -> returning ${exactToString(result)}`)

    return result
  }

  return {
    numLayers,
    layerAssignment: assignment,
    layerValues,
    realVarValues,
    realVarAssignments,
    conditionalProbabilityExact,
    // For backward compatibility, convert to float
    conditionalProbability: (phi: Proposition, psi: Proposition) => {
      return exactToFloat(conditionalProbabilityExact(phi, psi))
    }
  }
}

/**
 * Main LPS solver function.
 *
 * Algorithm:
 * 1. Extract conditioning events from constraints
 * 2. For each layer bound:
 *    a. Generate one stratified QF_NRA problem for the whole bounded LPS
 *    b. Let Z3 choose the first positive layer for each conditioning event
 *    c. If SAT, derive the event-to-layer assignment from the model
 * 3. If all layer bounds fail, return UNSAT
 */
export async function solveLPS(
  solver: WrappedSolver,
  tt: TruthTable,
  constraints: Constraint[],
  maxLayers?: number,
  abortSignal?: AbortSignal,
  timeoutMs?: number
): Promise<LPSSolverResult> {
  if (constraints.some(constraint => constraintIsKnownUnsat(tt, constraint))) {
    return { status: 'unsat' }
  }

  const events = extractConditioningEvents(tt, constraints)
  debugLog(`LPS Solver: Found ${events.length} conditioning events`)
  const deadline = timeoutMs === undefined ? undefined : Date.now() + timeoutMs
  const forcedLayerOneEvents = deriveForcedLayerOneEvents(tt, constraints)

  for (const [key, event] of forcedLayerOneEvents.entries()) {
    if (!events.some(e => propositionKey(e) === key)) {
      events.push(event)
    }
  }

  // Add ⊤ (tautology) to events if not present - it must be normal at layer 1
  const allStates = new Set(Array.from({ length: tt.n_states() }, (_, i) => i))
  const topKey = propositionKey(allStates)
  if (!events.some(e => propositionKey(e) === topKey)) {
    events.push(allStates)
  }

  const maxLayerBound = maxLayers ?? Math.max(1, events.length)
  const layerBounds = maxLayers === undefined
    ? Array.from({ length: maxLayerBound }, (_, i) => i + 1)
    : [maxLayerBound]
  debugLog(`LPS Solver: Max layers = ${maxLayerBound}`)

  const partition = buildLPSPartition(tt, constraints)
  let testedLayerBounds = 0

  for (const layerBound of layerBounds) {
    if (abortSignal?.aborted) {
      return { status: 'error', message: 'Cancelled' }
    }
    if (deadline !== undefined && Date.now() >= deadline) {
      return { status: 'unknown', time_limit: { scope: 'total' } }
    }

    debugLog(`LPS Solver: Trying stratified ${layerBound} layer(s)`)
    testedLayerBounds++

    let smtlib: string
    let isLinear = false
    try {
      const encoded = generateReducedStratifiedSMTLIB(tt, constraints, layerBound, partition)
      smtlib = encoded.smtlib
      isLinear = encoded.isLinear
    } catch (e: any) {
      return { status: 'error', message: e.message ?? String(e) }
    }
    debugLog(`LPS Solver: Stratified SMTLIB (first 500 chars):\n${smtlib.substring(0, 500)}...`)

    const attempts: PopperSolverAttempt[] = isLinear
      ? [{ smtlib, strategy: { tactic: 'qflra' }, ms: 1000, full_budget: true }]
      : [
        { smtlib, strategy: { tactic: 'pre-nlsat', params: { variable_ordering_strategy: 1 } }, ms: 150 },
      ]

    let result: WrappedSolverResult
    let checkTimeoutMs: number | undefined
    // True when the check's own limit, not the caller's timeout, is the shorter one.
    let checkLimitApplies = false
    const checkStarted = Date.now()
    try {
      const remainingMs = deadline === undefined ? undefined : Math.max(1, deadline - Date.now())
      checkLimitApplies = remainingMs !== undefined && remainingMs > CHECK_TIME_LIMIT_MS
      checkTimeoutMs = remainingMs === undefined ? undefined : Math.min(remainingMs, CHECK_TIME_LIMIT_MS)
      result = await solver.solve(smtlib, abortSignal, undefined, checkTimeoutMs, attempts)
      if (timeoutMs !== undefined) {
        await new Promise<void>(resolve => setTimeout(resolve, 0))
      }
    } catch (e: any) {
      return { status: 'error', message: e.message ?? String(e) }
    }

    if (result.status === 'sat') {
      debugLog(`LPS Solver: SAT found with ${layerBound} layer(s)`)
      debugLog(`LPS Solver: named_assignments_exact keys:`, Object.keys(result.named_assignments_exact))

      const layerValues = new Map<number, Map<number, ExactNumber>>()
      for (let k = 1; k <= layerBound; k++) {
        const layerMap = new Map<number, ExactNumber>()
        for (let bi = 0; bi < partition.buckets.length; bi++) {
          const bucket = partition.buckets[bi]
          const bucketVal = result.named_assignments_exact[`a_${k}_${bi + 1}`] ?? EXACT_ZERO
          const stateVal = bucket.length === 1 || exactIsZero(bucketVal)
            ? bucketVal
            : exactDiv(bucketVal, exactFromRational(rationalFromInt(bucket.length)))
          for (const s of bucket) {
            layerMap.set(s, stateVal)
          }
        }
        layerValues.set(k, layerMap)
      }

      // Z3 leaves a variable out of the model when its value does not matter
      // (for example `x` in `0*x = 0`). Any value satisfies the constraints
      // then; 0 is the one Z3's own model completion would choose.
      const realVarValues = new Map<string, ExactNumber>()
      const realVarAssignments = new Map<string, ModelAssignmentOutput>()
      for (const realVar of variables_in_constraints(constraints).real) {
        const smtName = real_variable_id(realVar)
        realVarValues.set(realVar, result.named_assignments_exact[smtName] ?? EXACT_ZERO)
        realVarAssignments.set(realVar, result.named_assignment_outputs[smtName] ?? { tag: 'literal', value: 0 })
      }

      const assignment = deriveLayerAssignmentFromValues(events, layerValues, layerBound)

      debugLog(`LPS Solver: Final layer values:`)
      for (let k = 1; k <= layerBound; k++) {
        const layerMap = layerValues.get(k)!
        const entries = Array.from(layerMap.entries()).map(([s, v]) => `state${s}=${exactToString(v)}`).join(', ')
        debugLog(`  Layer ${k}: ${entries}`)
      }

      debugLog(`LPS Solver: Derived layer assignment for conditioning events:`)
      for (const [key, layer] of assignment.entries()) {
        debugLog(`  ${key} -> layer ${layer}`)
      }

      const model = buildLPSModelFromResult(tt, assignment, layerValues, layerBound, realVarValues, realVarAssignments)

      debugLog(`LPS Solver: ${testedLayerBounds} stratified layer bound(s) tested`)
      return { status: 'sat', model }
    } else if (result.status === 'cancelled') {
      return { status: 'error', message: 'Cancelled' }
    } else if (result.status === 'exception') {
      console.error(`LPS Solver: Z3 exception: ${result.message}`)
      return { status: 'error', message: result.message }
    } else if (result.status === 'unknown') {
      // 'unknown' at (or within a moment of) the limit means Z3's own timeout fired.
      const timedOut = checkTimeoutMs !== undefined &&
        (result.reason === 'timeout' || Date.now() - checkStarted >= checkTimeoutMs - 250)
      const timeLimit: LPSTimeLimit | undefined = !timedOut ? undefined
        : checkLimitApplies ? { scope: 'check', limit_ms: CHECK_TIME_LIMIT_MS, layers: layerBound }
        : { scope: 'total' }
      return {
        status: 'unknown',
        ...(result.reason === undefined ? {} : { reason: result.reason }),
        ...(timeLimit === undefined ? {} : { time_limit: timeLimit }),
      }
    }
  }

  debugLog(`LPS Solver: ${testedLayerBounds} stratified layer bound(s) tested - UNSAT`)

  return { status: 'unsat' }
}
