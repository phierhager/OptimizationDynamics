/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Batteries.Tactic.Alias
public import Batteries.Tactic.Lint.Basic
public meta import Lean.Meta.CongrTheorems
import Lean.Exception

/-!
# Taxonomy of convergence results

Every theorem under `OptimizationDynamics.Convergence` is classified by the attribute

```lean
@[convergence (problem := monotone) (algorithm := mirrorProx) (mode := ergodic) (rate := "O(1/T)")]
```

recording the *problem class* it applies to, the *algorithm class*, the *mode*
of convergence, and optionally the rate. All three classes come from the controlled vocabularies
`problemClasses`, `algorithmClasses` and `modes` below, so that typos are compile errors and the
generated `docs/RESULTS_MATRIX.md` (problem class × algorithm class) stays meaningful. Keys
also appear in result URLs and JSON. Keep existing keys valid during a deprecation cycle, and
prefer changing a description when its meaning stays the same.

The `taxonomy` environment linter (`lake lint`) requires every public theorem in
`OptimizationDynamics.Convergence` to carry exactly one `@[convergence]` attribute or be a plain
theorem alias of a classified theorem.
-/

public meta section

open Lean Elab

namespace OptimizationDynamics.Taxonomy

/-- Problem classes, with descriptions. -/
def problemClasses : List (String × String) := [
  ("general", "no structural assumption beyond regularity (e.g. Lipschitz operators)"),
  ("discountedMDP", "finite discounted Markov decision problems in cost form"),
  ("discountedStochasticGame", "finite discounted zero-sum stochastic games"),
  ("finiteMarkovChain", "finite-state Markov transition kernels and invariant laws"),
  ("markovChain", "Markov transition kernels and invariant laws on measurable state spaces"),
  ("monotone", "monotone operators / monotone games"),
  ("stronglyMonotone", "strongly monotone operators / games"),
  ("cocoercive", "cocoercive operators"),
  ("cohypomonotone", "cohypomonotone operators"),
  ("minty", "operators with a Minty solution, possibly subject to a strict Minty condition"),
  ("weakMinty", "operators with a weak Minty solution"),
  ("strongMinty", "operators with a strong Minty condition at a solution"),
  ("linear", "linear operators / affine variational inequalities (e.g. spectral classes Lin(L, ρ))"),
  ("convexConcave", "convex-concave saddle-point problems / two-player zero-sum games"),
  ("bilinear", "bilinear (matrix) zero-sum games"),
  ("regularized",
    "regularized (e.g. entropy-regularized) games; convergence to the regularized equilibrium (QRE)"),
  ("potential", "potential games"),
  ("harmonic", "harmonic games"),
  ("finiteNormalForm", "finite normal-form games in mixed strategies"),
  ("bayesian", "Bayesian games and auctions"),
  ("mobiusPricing", "Möbius Bayesian bidding and pricing games under symmetric self-play"),
  ("transportDamping", "first-order transport–damping equations"),
  ("entropicTransport", "finite entropic optimal transport with positive marginals"),
  ("budgetedAuction",
    "repeated auctions with budget- or ROI-constrained bidders (pacing, autobidding)"),
  ("oligopoly", "oligopoly pricing and quantity games (Bertrand, Cournot)"),
  ("convexOptimization", "convex minimization"),
  ("smoothOptimization", "smooth minimization, possibly nonconvex"),
  ("polyakLojasiewicz", "minimization under the Polyak–Łojasiewicz inequality"),
  ("kurdykaLojasiewicz", "descent under a Kurdyka–Łojasiewicz inequality")
]

/-- Algorithm classes (learning dynamics), with descriptions. -/
def algorithmClasses : List (String × String) := [
  ("linearSpanFirstOrder", "first-order methods with the linear-span restriction"),
  ("anyFirstOrder", "every method in a class of first-order oracle methods (lower bounds)"),
  ("anyJacobianVector", "every method in a class of oracle methods that may also query \
    Jacobian–vector products (lower bounds)"),
  ("gradientDescentAscent", "simultaneous or alternating gradient descent-ascent"),
  ("mirrorDescent", "mirror descent, including online and stochastic variants"),
  ("followTheRegularizedLeader", "follow the regularized leader"),
  ("multiplicativeWeights", "multiplicative weights / Hedge / exponential weights"),
  ("mirrorProx", "mirror-prox (Bregman extragradient)"),
  ("extragradient", "(projected) extragradient"),
  ("extragradientPlus", "extragradient with a smaller update than extrapolation step (EG+)"),
  ("optimisticGradient", "optimistic gradient descent–ascent (OGDA)"),
  ("optimisticMirrorDescent", "optimistic mirror descent with predictable loss covectors"),
  ("popov", "Popov's method / past extragradient"),
  ("proximalPoint", "proximal point method"),
  ("proximalGradient", "proximal gradient for composite minimization"),
  ("proximalAlternating", "successive proximal minimization of two objective slices"),
  ("blockCoordinate", "successive exact minimization of two coordinate slices"),
  ("frankWolfe", "conditional gradient / Frank–Wolfe methods"),
  ("sinkhorn", "alternating finite Sinkhorn row and column scalings"),
  ("acceleratedProximalGradient",
    "Nesterov's estimate-sequence acceleration for composite minimization"),
  ("projectedGradient", "projected gradient / projection method"),
  ("fista", "FISTA accelerated proximal gradient"),
  ("picard", "Picard iteration"),
  ("valueIteration", "Bellman or Shapley value iteration"),
  ("qValueIteration", "exact action-value Bellman iteration for discounted decision processes"),
  ("policyEvaluation", "iterative Bellman evaluation of a fixed Markov policy"),
  ("policyIteration", "exact greedy policy improvement with exact policy evaluation"),
  ("markovTransition", "propagation of probability laws by a Markov transition kernel"),
  ("krasnoselskiiMann", "Krasnosel'skiĭ–Mann relaxation of a nonexpansive map"),
  ("forwardBackward", "forward–backward splitting"),
  ("forwardBackwardForward", "Tseng forward–backward–forward splitting"),
  ("douglasRachford", "Douglas–Rachford splitting"),
  ("davisYin", "Davis–Yin three-operator splitting"),
  ("chambollePock", "Chambolle–Pock primal–dual hybrid gradient (PDHG)"),
  ("augmentedLagrangian", "augmented Lagrangian method / method of multipliers"),
  ("admm", "alternating direction method of multipliers (ADMM)"),
  ("robbinsMonro", "Robbins–Monro stochastic approximation"),
  ("halpern", "Halpern iteration / anchoring"),
  ("fictitiousPlay", "fictitious play"),
  ("bestResponse", "best-response dynamics"),
  ("betterResponse", "better-response dynamics (finite improvement paths)"),
  ("bandit", "bandit algorithms (uniform exploration, EXP3, UCB, importance weighting)"),
  ("smoothBestResponse", "smoothed (logit / quantal) best-response dynamics"),
  ("mirrorFlow", "continuous-time mirror flow"),
  ("gradientFlow", "continuous-time gradient flow"),
  ("transportDampingFlow", "continuous transport–damping flow"),
  ("monotoneFiniteDifference", "monotone finite-difference schemes"),
  ("acceleratedGradientFlow", "accelerated gradient flow with time-dependent damping"),
  ("acceleratedGradient", "Nesterov accelerated gradient descent"),
  ("gradientDescent", "gradient descent"),
  ("subgradient", "classical subgradient method"),
  ("feedbackIteration", "iteration of an algorithm represented in feedback form"),
  ("sufficientDecrease", "descent with sufficient decrease and a relative-error bound"),
  ("langevin", "the unadjusted Langevin algorithm"),
  ("newton", "Newton iteration for a differentiable equation"),
  ("consensus", "linear consensus by a stochastic mixing matrix"),
  ("eulerMaruyama", "Euler–Maruyama discretization of stochastic differential equations")
]

/-- Modes of convergence, with descriptions. -/
def modes : List (String × String) := [
  ("totalVariation", "convergence in total variation of probability laws"),
  ("wassersteinOne", "convergence of probability laws in Wasserstein-1 transport cost"),
  ("ergodic", "convergence of averaged iterates"),
  ("lastIterate", "convergence of the last iterate"),
  ("flowTracking", "vanishing tracking error over bounded forward time windows"),
  ("bestIterate", "convergence of the best iterate so far"),
  ("subsequential", "every cluster point of the iterates is a solution (no convergence claimed)"),
  ("almostSure", "almost-sure convergence of a stochastic method"),
  ("inExpectation", "convergence in expectation of a stochastic method"),
  ("inDistribution", "convergence in distribution of actual normalized stochastic samples"),
  ("highProbability", "high-probability bounds for a stochastic method"),
  ("timeUniform", "time-uniform (anytime) high-probability bounds"),
  ("regret", "regret bounds"),
  ("lowerBound", "lower bounds on what any method in the class can achieve"),
  ("nonConvergence",
    "the method does not converge, or converges to a non-solution, on some instance of the class")
]

/-- The classification of a convergence result. -/
structure Entry where
  /-- The classified declaration. -/
  declName : Name
  /-- The problem class. -/
  problem : String
  /-- The algorithm class. -/
  algorithm : String
  /-- The mode of convergence. -/
  mode : String
  /-- The rate, as free text (empty if the result is qualitative). -/
  rate : String
  deriving BEq, Hashable, Repr, Inhabited

/-- Serialize a classification to JSON (consumed by `scripts/check_citations.py`). -/
def Entry.toJsonObj (e : Entry) : Json :=
  Json.mkObj [("decl", toJson e.declName.toString), ("problem", toJson e.problem),
    ("algorithm", toJson e.algorithm), ("mode", toJson e.mode), ("rate", toJson e.rate)]

/-- The environment extension storing all classifications. -/
initialize taxonomyExt : SimplePersistentEnvExtension Entry (Array (Array Entry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn entries := entries
    addEntryFn entries _ := entries
  }

/-- All classifications visible in the environment. -/
def allEntries (env : Environment) : Array Entry :=
  (taxonomyExt.getState env).flatten ++ (taxonomyExt.getEntries env).toArray

/-- The classification of `declName`, if any. -/
def find? (env : Environment) (declName : Name) : Option Entry :=
  (allEntries env).find? (·.declName == declName)

/-- `@[convergence (problem := g) (algorithm := a) (mode := m) (rate := "…")]` classifies a
convergence result; `g`, `a`, `m` must belong to `problemClasses`, `algorithmClasses`, `modes`. -/
syntax (name := convergence) "convergence"
  " (" &"problem" " := " ident ")" " (" &"algorithm" " := " ident ")" " (" &"mode" " := " ident ")"
  (" (" &"rate" " := " str ")")? : attr

/-- Check that `id` belongs to `vocab`, with an error listing the admissible values. -/
def checkVocab (kind : String) (vocab : List (String × String)) (id : Ident) : CoreM String := do
  let s := id.getId.toString
  unless vocab.any (·.1 == s) do
    throwErrorAt id "unknown {kind} `{s}`; admissible values: {", ".intercalate (vocab.map (·.1))}. \
      Extend the vocabulary in `OptimizationDynamics/Meta/Taxonomy.lean` if needed."
  return s

initialize registerBuiltinAttribute {
  name := `convergence
  descr := "Classify a convergence result by problem class, algorithm class and mode."
  add := fun decl stx _kind => do
    let `(attr| convergence (problem := $g) (algorithm := $a) (mode := $m) $[(rate := $r)]?) := stx
      | throwUnsupportedSyntax
    if (find? (← getEnv) decl).isSome then
      throwError "`{decl}` is already classified; a result has exactly one classification"
    let entry : Entry := {
      declName := decl
      problem := ← checkVocab "problem class" problemClasses g
      algorithm := ← checkVocab "algorithm class" algorithmClasses a
      mode := ← checkVocab "mode" modes m
      rate := (r.map (·.getString)).getD "" }
    modifyEnv (taxonomyExt.addEntry · entry)
  applicationTime := .afterTypeChecking
}

/-- Module prefix whose public theorems must be classified. -/
def classifiedModulePrefix : Name := `OptimizationDynamics.Convergence

private def declarationModule? (env : Environment) (declName : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? declName
  env.header.moduleNames[idx.toNat]?

/-- Whether `declName` must carry a `@[convergence]` classification. -/
def requiresClassification (env : Environment) (declName : Name) : Bool := Id.run do
  let some info := env.find? declName | return false
  unless info matches .thmInfo _ do return false
  if declName.isInternalDetail || isPrivateName declName then return false
  -- These auxiliary theorems are generated by Lean, as recorded in its congruence extension.
  if (Lean.Meta.congrKindsExt.find? env declName).isSome then return false
  if let some (.plain target) := Batteries.Tactic.Alias.aliasExt.find? env declName then
    if (find? env target).isSome then return false
  let some modName := declarationModule? env declName | return false
  return classifiedModulePrefix.isPrefixOf modName

private def followsAlgorithmTheoremName (entry : Entry) : Bool := Id.run do
  let .str _ shortName := entry.declName | return false
  return match shortName.splitOn "_" with
  | algorithm :: quantity :: relation =>
    let names := match entry.algorithm with
      | "fista" => ["fista", "restartedFista"]
      | "popov" => ["projectedPopov"]
      | name => [name]
    let outcome := String.intercalate "_" ((quantity :: relation).takeWhile (· != "of"))
    let standardOutcome := entry.mode == "lastIterate" &&
      ["weak_convergence", "last_iterate_convergence", "linear_convergence",
        "linear_energy_bound", "halving_rate", "inexact_shadows_weak_convergence"].contains outcome
    names.contains algorithm &&
      (standardOutcome || relation.any (fun word ↦ ["eq", "le", "lt", "tendsto"].contains word))
  | _ => false

/-- Check classification, placement, and naming in the normalized convergence families. -/
@[env_linter] def _root_.Batteries.Tactic.Lint.taxonomy : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "All convergence results are classified."
  errorsFound := "CONVERGENCE CLASSIFICATION AND API PROBLEMS:"
  test declName := do
    let env ← getEnv
    if let some entry := find? env declName then
      let some moduleName := declarationModule? env declName | return none
      if (`OptimizationDynamics).isPrefixOf moduleName &&
          !classifiedModulePrefix.isPrefixOf moduleName &&
          !(`OptimizationDynamics.LowerBound).isPrefixOf moduleName then
        return some "classified results belong in Convergence or LowerBound"
      let normalized := [`OptimizationDynamics.Convergence.Splitting,
        `OptimizationDynamics.Convergence.ProximalGradient, `OptimizationDynamics.Convergence.Popov,
        `OptimizationDynamics.Convergence.ProjectedGradient]
      if normalized.any (·.isPrefixOf moduleName) && !followsAlgorithmTheoremName entry then
        return some "use algorithm_quantity_relation[_assumptions] or the standard convergence outcome"
    else if requiresClassification env declName then
      return some "missing `@[convergence (problem := …) (algorithm := …) (mode := …)]`"
    return none

end OptimizationDynamics.Taxonomy
