# Feedback Policies, Finite-Horizon Costs, and State-Constrained Viability (`13.04`, `13.07`, `13.09`)

This note summarizes the continuous-time formalizations upgrading roadmap items **`13.04`**, **`13.07`**, and **`13.09`** from discrete finite-horizon models to general Carathéodory–Lipschitz controlled systems on complete real Banach, Hilbert, and finite-dimensional normed spaces.

## Modules

1. **`OptimizationDynamics/OptimalControl/ConstrainedViability.lean` (`13.04` — State and control constraints)**
   - `state_constrained_control_invariance_hilbert`: contingent-cone (`posTangentConeAt`) forward invariance on arbitrary closed subsets (no convexity, boundedness, or finite dimension) of arbitrary real Hilbert spaces, reusing `ODE.mem_closed_of_ac_ae_tangent_lipschitz_hilbert`.
   - `state_constrained_control_invariance_barrier`: nonsmooth Clarke barrier forward invariance for locally Lipschitz barriers `h : E → ℝ` and interval-integrable growth moduli `m` on arbitrary real Banach spaces, reusing `ODE.sublevel_invariant_of_clarke_barrier`.
   - `state_constrained_control_invariance_bony_brezis`: Bony–Brezis proximal outer-normal forward invariance on closed proximinal subsets of arbitrary real Hilbert spaces, obtained via zero extension outside `[S.a, S.b]` and `ODE.IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_bony_brezis`.
   - `exists_viable_state_constrained_control`: global viable locally Lipschitz trajectory and globally Borel-measurable admissible control synthesis `u : ℝ → U` (`u t ∈ U_ad` everywhere) for jointly continuous linear-growth systems with convex velocity sets `f(x, U_ad)` and compact nonempty `U_ad` in a Polish Borel space, combining `ODE.IsMarchaudMap.exists_global_viable_solution` ([aubin1984]) with `Correspondence.filippov_measurable_selection_of_compact` ([filippov1967]).
   - `exists_viable_control_iff_tangency`: exact tangency equivalence characterizing global state-constrained controlled viability.

2. **`OptimizationDynamics/OptimalControl/FeedbackPolicies.lean` (`13.07` — Feedback policies)**
   - `IsFeedbackAdmissible`: Carathéodory state-feedback laws `π : ℝ → E → U` mapping continuous curves to measurable controls, landing in `S.admissible t` a.e., and inducing an `L¹`-Carathéodory–Lipschitz closed-loop vector field with modulus `k_π`.
   - `feedback_closed_loop_exists_unique`: unique continuous closed-loop trajectory on arbitrary complete real Banach spaces.
   - `feedback_closed_loop_stability`: Grönwall continuous dependence on initial states and integrated closed-loop vector-field residuals.
   - `feedback_open_loop_realization`: every admissible feedback law induces an admissible open-loop control `u_π t = π t (x_π t)` whose open-loop state trajectory equals `x_π` identically on `[S.a, S.b]`.
   - `feedback_dpp_semigroup`: dynamic-programming flow/semigroup consistency across any intermediate time `s ∈ [S.a, S.b]` on arbitrary complete real Banach spaces ([bellman1957]).
   - `feedback_state_constraint_invariance_hilbert`: contingent-cone forward invariance of closed subsets of arbitrary real Hilbert spaces under closed-loop feedback ([clarke1998]).
   - `feedback_state_constraint_invariance_barrier`: nonsmooth Clarke barrier forward invariance under closed-loop feedback on arbitrary real Banach spaces ([clarke1998]).

3. **`OptimizationDynamics/OptimalControl/FiniteHorizonCost.lean` (`13.09` — Finite-horizon cost functionals)**
   - Reuses `bolzaCost` and `reducedBolzaCost` from `OptimizationDynamics/OptimalControl/OpenLoop.lean` and introduces `mayerCost`, `lagrangeCost`, `openLoopCostSet`, `feedbackCostSet`, `bolzaValueOpenLoop`, and `bolzaValueFeedback`.
   - `bolza_eq_mayer_reduction`: exact augmented-state `(x, z) ∈ E × ℝ` Bolza-to-Mayer reduction via the absolutely continuous running-cost accumulator.
   - `bolza_eq_lagrange_reduction`: exact Bolza-to-Lagrange reduction for `C¹` terminal costs on arbitrary complete real Banach spaces via the fundamental theorem of calculus.
   - `bolza_cost_mono`: monotonicity of `reducedBolzaCost` under terminal and a.e. running cost ordering.
   - `bolza_cost_concat_add`: exact switching-time additivity of `reducedBolzaCost` under open-loop control concatenation ([bellman1957]).
   - `bolza_cost_lipschitz_stability`: joint Lipschitz/Grönwall stability of `reducedBolzaCost` in initial state, control-field residual, and running-cost control residual.
   - `bolza_value_comparison`: comparison principle for `bolzaValueOpenLoop`.
   - `bolza_value_lipschitz_in_state`: explicit Lipschitz regularity of the finite-horizon optimal value function in the initial state on arbitrary complete real Banach spaces ([bardi1997]).
   - `inf_feedback_cost_eq_inf_open_loop_cost`: exact equality of achievable cost sets and optimal finite-horizon Bolza values over feedback vs open-loop policies, bridging `13.07` and `13.09` ([bardi1997]).

## References

All citations reuse existing entries in `docs/references.bib`:
- `[aubin1984]` — Aubin and Cellina, *Differential Inclusions*.
- `[bardi1997]` — Bardi and Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of Hamilton–Jacobi–Bellman Equations*.
- `[bellman1957]` — Bellman, *Dynamic Programming*.
- `[clarke1998]` — Clarke, Ledyaev, Stern, and Wolenski, *Nonsmooth Analysis and Control Theory*.
- `[filippov1967]` — Filippov, *Classical solutions of differential equations with multivalued right-hand side*.
