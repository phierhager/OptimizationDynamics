# Controlled Processes, State-Dependent Admissibility, and POMDP Filtering (`4.01`, `4.04`, `4.05`)

This note summarizes the completion of Section 4 roadmap entries `4.01`, `4.04`, and `4.05`
(`Partial` → `Checked`), closing all 25/25 entries of Section 4.

## Modules

1. `OptimizationDynamics/Probability/AdmissibleControlledProcess.lean` (`4.04`):
   - `AdmissibleActions S A`: nonempty closed-valued Effros-measurable state-dependent
     admissibility correspondence on an arbitrary measurable state space `S` and Polish Borel
     action space `A`.
   - `exists_admissible_stationary_policy` (`[hernandezlerma1996]`): constructs a measurable
     deterministic admissible Markov policy via Kuratowski–Ryll-Nardzewski selection
     (`exists_measurable_forall_mem`).
   - `repair_admissible_policy_of_ae` (`[hernandezlerma1996]`): repairs a `μ`-a.e. admissible
     policy kernel into an everywhere-admissible Markov kernel without altering `μ.compProd π` or
     `P.policyTransition π ∘ₘ μ`.
   - `admissible_stateActionTrajectoryMeasure_ae` (`[hernandezlerma1996]`): proves that under any
     admissible full-history `StateActionPolicy`, the constructed Ionescu–Tulcea trajectory law
     places every sampled action `(ω n).2` in `admissible (ω n).1` almost surely for all `n`.

2. `OptimizationDynamics/Probability/ControlledObservation.lean` (`4.01`, `4.05`):
   - `ControlledObservationProcess S A O`: partially observed controlled Markov process (POMDP)
     extending `ControlledMarkovProcess` with a Markov observation kernel `obs : Kernel S O`.
   - `ObsActionPolicy` & `trajectoryMeasure`: full latent-observed trajectory law on
     `ℕ → S × O × A` constructed by Ionescu–Tulcea for policies depending only on observed
     `(O, A)` histories.
   - `beliefKernel`: exact regular conditional posterior state law given the observed history `H_n`
     on standard Borel spaces `(S, O, A)`.
   - `condDistrib_nextState_given_obsHistory` & `condDistrib_nextObs_given_obsHistory`
     (`[bertsekas1978]`): exact partial-observation conditional state-transition and predictive
     observation identities averaging over `beliefKernel`.
   - `bayes_belief_update_disintegration` & `bayes_belief_update_density` (`[bertsekas1978]`):
     exact recursive Bayesian belief-update equations in both general standard-Borel disintegration
     form and explicit Radon–Nikodym likelihood-ratio form.

3. `OptimizationDynamics/Probability/ControlledSDE.lean` (`4.01`):
   - `AdmissibleControl` & `ControlledMultiSDEData`: predictable multidimensional controlled Itô
     SDE interface bridged directly to `NonautonomousMultiSDEData` / `GlobalMultiSDE`.
   - `existsUnique_controlled_multi_sde` (`[mathfin2026calculus]`): global `[0, ∞)` existence and
     pathwise uniqueness of path-continuous strong solutions for every strongly predictable
     admissible control.
   - `controlled_multi_sde_l2_moment_bound`: exponential `L²` moment bound on every finite horizon.

4. `OptimizationDynamicsTest/DecisionProcess/ControlledPOMDPChecked.lean`:
   - Concrete state-dependent admissibility example on `ℝ × ℝ` (`A(s) = [-|s|, |s|]`), binary
     POMDP Bayesian belief-update check on `Bool`, and `#print axioms` on all 8 `@[main_result]`
     declarations.
