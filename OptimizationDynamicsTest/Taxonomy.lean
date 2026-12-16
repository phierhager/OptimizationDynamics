/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.ConvexOptimization
import OptimizationDynamics.Meta.Taxonomy
import Lean.Elab.Command

/-! Regression checks for published taxonomy keys and proximal-gradient classifications. -/

open Lean OptimizationDynamics.Taxonomy

run_cmd do
  let stable : List (String × List String × List (String × String)) := [
    ("problem", ["general", "discountedMDP", "discountedStochasticGame", "finiteMarkovChain",
      "markovChain",
      "monotone", "stronglyMonotone", "cocoercive", "cohypomonotone",
      "minty", "weakMinty", "strongMinty", "linear", "convexConcave", "bilinear", "regularized",
      "potential", "harmonic", "finiteNormalForm", "bayesian", "budgetedAuction", "oligopoly",
      "convexOptimization", "smoothOptimization", "polyakLojasiewicz", "kurdykaLojasiewicz"],
      problemClasses),
    ("algorithm", ["linearSpanFirstOrder", "anyFirstOrder", "anyJacobianVector",
      "gradientDescentAscent", "mirrorDescent", "followTheRegularizedLeader",
      "multiplicativeWeights", "mirrorProx", "extragradient", "extragradientPlus",
      "optimisticGradient", "optimisticMirrorDescent", "popov", "proximalPoint", "proximalGradient",
      "proximalAlternating", "blockCoordinate", "frankWolfe", "acceleratedProximalGradient",
      "projectedGradient",
      "fista", "picard", "valueIteration", "qValueIteration", "policyEvaluation", "policyIteration",
      "markovTransition",
      "krasnoselskiiMann", "forwardBackward", "forwardBackwardForward",
      "douglasRachford", "davisYin", "chambollePock", "robbinsMonro", "halpern", "fictitiousPlay",
      "bestResponse", "betterResponse", "bandit", "smoothBestResponse", "mirrorFlow",
      "gradientFlow", "acceleratedGradientFlow", "acceleratedGradient", "gradientDescent",
      "subgradient", "feedbackIteration", "sufficientDecrease", "langevin", "newton",
      "consensus"], algorithmClasses),
    ("mode", ["ergodic", "lastIterate", "flowTracking", "bestIterate", "subsequential",
      "almostSure", "inExpectation", "highProbability", "timeUniform", "regret", "lowerBound",
      "nonConvergence", "totalVariation", "wassersteinOne"], modes)
  ]
  for (dimension, keys, vocabulary) in stable do
    for key in keys do
      unless vocabulary.any (·.1 == key) do
        throwError "taxonomy removed the {dimension} key '{key}'"

run_cmd do
  let env ← getEnv
  let accelerated := `OptimizationDynamics.acceleratedProximalGradient_linear_convergence
  let expected : List (Name × String) := [
    (`OptimizationDynamics.proximalGradient_objective_gap_le, "proximalGradient"),
    (`OptimizationDynamics.proximalGradient_linear_convergence, "proximalGradient"),
    (accelerated, "acceleratedProximalGradient"),
    (`OptimizationDynamics.fista_objective_gap_le, "fista"),
    (`OptimizationDynamics.restartedFista_linear_convergence, "fista")]
  for (decl, algorithm) in expected do
    let some entry := find? env decl | throwError "missing convergence classification for '{decl}'"
    unless entry.algorithm == algorithm do
      throwError "'{decl}' is classified as '{entry.algorithm}', expected '{algorithm}'"
  let former := `OptimizationDynamics.acceleratedProximalGradient_linearConvergence
  let some (.plain target) := Batteries.Tactic.Alias.aliasExt.find? env former
    | throwError "missing accelerated proximal-gradient compatibility alias"
  unless target == accelerated && !requiresClassification env former do
    throwError "the accelerated proximal-gradient alias must use its target's classification"
  if (allEntries env).any (·.declName == former) then
    throwError "the accelerated proximal-gradient alias has its own classification"
