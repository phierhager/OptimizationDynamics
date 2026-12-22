# Extensive-Form Refinements (`10.14`–`10.16`) — Checked

This note summarizes the formalization upgrading roadmap entries **`10.14`**, **`10.15`**, and
**`10.16`** from `Partial` to `Checked`, strictly in new extension modules without modifying any
pre-existing Lean file or shared taxonomy/registry file.

## Modules

1. **`OptimizationDynamics/Game/SubgamePerfectInfinite.lean`** (`10.14`):
   - *Imperfect-information subgame perfection (`[selten1975]`)*: defines `GameTree.IsBehavioralNE`,
     `GameTree.IsSubtree`, `GameTree.IsProperSubgame` (info-set-closed subtrees), and
     `GameTree.IsImperfectInfoSPE`. Proves:
     - `single_dev_implies_full_dev_of_perfect_recall` (agent-normal-form single-info-set optimality
       implies full multi-info-set behavioral optimality on `lowerBoundSimplex` polytopes under
       perfect recall, by induction on `(prior i u).length`),
     - `imperfect_info_spe_of_extensive_form_thp`,
     - `exists_imperfect_info_spe` (every finite perfect-recall `GameTree` with strictly positive
       chance probabilities admits a full imperfect-information SPE).
   - *Infinite-horizon discounted games & One-Shot Deviation Principle (`[fudenberg1991]`)*: defines
     `InfiniteHorizonGame ι A` (arbitrary player set `ι`, arbitrary possibly infinite action types
     `A : ι → Type*`, heterogeneous discount factors `0 ≤ δ i < 1`, uniformly bounded stage losses),
     `playFrom`, `contLoss`, `oneShotDev`, `IsInfiniteHorizonSPE`, `HasNoOneShotDev`, and proves
     `one_shot_deviation_principle` (`↔`).

2. **`OptimizationDynamics/Game/SequentialEquilibrium.lean`** (`10.15`):
   - *Kreps–Wilson sequential equilibrium (`[kreps1982]`)*: defines `GameTree.IsConsistentAssessment`
     and `GameTree.IsSequentialEquilibrium`, proving `sequential_eq_is_pbe` and
     `exists_sequential_equilibrium` on finite perfect-recall trees with strictly positive chance.
   - *Signaling games & Cho–Kreps Intuitive Criterion (`[cho1987]`)*: defines `SignalingGame`,
     `IsPBE`, `IsSequential`, `EquilibriumDominated`, and `PassesIntuitiveCriterion`, proving
     `signaling_pbe_is_sequential` (explicit off-path vanishing trembles) and
     `intuitive_criterion_of_surviving_type_best_response`.

3. **`OptimizationDynamics/Game/ExtensiveTHPAndProper.lean`** (`10.16`):
   - *Extensive-form trembling-hand perfection (`[selten1975]`)*: defines
     `GameTree.IsExtensiveFormTHP` and proves `exists_extensive_form_thp`,
     `extensiveFormTHP_is_single_dev_nash`, and `extensiveFormTHP_induces_sequential` (`[kreps1982]`).
   - *Myerson proper equilibrium (`[myerson1978]`)*: defines `IsEpsProper` and `IsProperEquilibrium`
     and proves `exists_proper_equilibrium` (via `kakutani_fixedPoint`) and
     `proper_equilibrium_is_trembling_hand_perfect`.

## Verification

- `OptimizationDynamicsTest/Game/ExtensiveRefinementsCheckedTest.lean` provides non-vacuous
  instantiations for `10.14`, `10.15`, and `10.16` and audits `#print axioms` on all 13
  `@[main_result]` declarations.
- Verification runs `lake build --wfail`, per-module `lake lint --`, and `lake shake` with zero
  errors or warnings.
