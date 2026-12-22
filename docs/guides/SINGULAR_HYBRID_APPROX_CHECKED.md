# Singular Perturbation, Two-Timescale, Hybrid, and Approximation Theorems (`3.21`–`3.24`)

This note documents the four modules completing Section 3 (`3.21`–`3.24`). All results hold on
arbitrary real Banach spaces `E`, `F` (or arbitrary real Hilbert spaces `H` for `L²` martingale
noise), with zero avoidable `FiniteDimensional`, `EuclideanSpace`, `Fintype`, or scalar `ℝ`
restrictions.

## Modules

- [`OptimizationDynamics/Dynamics/SingularPerturbation.lean`](../../OptimizationDynamics/Dynamics/SingularPerturbation.lean) (`3.21`)
- [`OptimizationDynamics/Dynamics/TwoTimescale.lean`](../../OptimizationDynamics/Dynamics/TwoTimescale.lean) (`3.22`)
- [`OptimizationDynamics/Dynamics/HybridSystems.lean`](../../OptimizationDynamics/Dynamics/HybridSystems.lean) (`3.23`)
- [`OptimizationDynamics/Dynamics/DiscreteContinuousApprox.lean`](../../OptimizationDynamics/Dynamics/DiscreteContinuousApprox.lean) (`3.24`)
- [`OptimizationDynamicsTest/Dynamics/SingularHybridApproxChecked.lean`](../../OptimizationDynamicsTest/Dynamics/SingularHybridApproxChecked.lean) (concrete non-vacuous witnesses and `#print axioms` checks)

## `3.21` — Singular Perturbation Theory (`SingularPerturbation.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `tikhonov_singular_perturbation_exists` | `[khalil2002]` (`adapted`) | Global existence and uniqueness of coupled `(x_ε, y_ε)` trajectories on arbitrary complete real Banach spaces `E × F` via `exists_unique_integralCurve_of_lipschitzWith`. |
| `tikhonov_boundary_layer_decay` | `[khalil2002]` (`adapted`) | Exponential boundary-layer decay plus `O(ε)` slow-manifold drift bound from an abstract energy differential inequality `W'(t) ≤ -(γ / ε) W(t) + C_d`. |
| `tikhonov_singular_perturbation_bound` | `[khalil2002]` (`adapted`) | Finite-horizon `[0, T]` Tikhonov `O(ε)` error bound on `‖x_ε(t) - x₀(t)‖` in arbitrary real Banach spaces via direct right-derivative comparison. |
| `tikhonov_singular_perturbation_tendsto` | `[khalil2002]` (`adapted`) | Uniform convergence of both `x_ε(t) → x₀(t)` and `y_ε(t) → h(t, x₀(t))` over `[t₁, T]` (`t₁ > 0`) as `ε → 0⁺`. |
| `tikhonov_composite_lyapunov_exp_stability` | `[khalil2002]` (`adapted`) | Khalil Theorem 11.4 explicit convex weight `d ∈ (0, 1)` and decay constant `μ > 0` for all `0 < ε < ε* = α₁ α₂ / (α₁ γ₂ + β₁ β₂)`. |

## `3.22` — Two-Timescale Dynamical Systems (`TwoTimescale.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `two_timescale_ode_tracking_tendsto` | `[khalil2002]` (`adapted`) | Continuous-time tracking `W(t) → 0` under timescale separation `a(t) / b(t) → 0` and divergent fast time `B(t) = ∫₀ᵗ b → ∞`. |
| `two_timescale_fast_tracking_bound` | `[borkar1997]` (`adapted`) | One-step deterministic fast-variable tracking recursion on arbitrary real Banach spaces `E × F`. |
| `two_timescale_discrete_convergence` | `[borkar1997]` (`adapted`) | Diminishing-stepsize coupled convergence `e_k → 0` and `d_k → 0` for arbitrary non-summable positive schedules `α, β`. |
| `two_timescale_linear_rate_geometric` | `folklore` | Constant-stepsize geometric decay at explicit rate `ρ = max ρ_x (ρ_y + L_xy α / w) < 1` to neighborhood `Δ / (1 - ρ)`. |
| `two_timescale_stochastic_l2_bound` | `[borkar1997]` (`adapted`) | Non-asymptotic finite-time `L²` tracking recursion on arbitrary probability spaces `(Ω, μ)` and arbitrary real Hilbert spaces `H`. |

## `3.23` — Hybrid Dynamical Systems (`HybridSystems.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `hybrid_flow_exists_unique_between_jumps` | `[goebel2012]` (`adapted`) | Unique Banach-space flow segments between jumps for globally Lipschitz `flowMap`. |
| `hybrid_zeno_free_of_dwell_time` | `[goebel2012]` (`adapted`) | Strict minimum dwell time `τ > 0` implies `j * τ ≤ t_j`, `t_j → ∞`, and jump count `j ≤ T / τ`. |
| `hybrid_forward_invariance` | `[goebel2012]` (`adapted`) | Simultaneous flow-and-jump forward invariance for arbitrary hybrid executions. |
| `hybrid_lyapunov_exp_stability` | `[goebel2012]` (`adapted`) | Uniform hybrid exponential decay `exp(-min λ_C λ_D * (s + j)) * V(x 0 0)`. |
| `hybrid_average_dwell_time_stability` | `[goebel2012]` (`adapted`) | Average dwell-time exponential stability permitting destabilizing jumps `V(x⁺) ≤ μ V(x)` (`μ ≥ 1`) with explicit rate `λ_C - log μ / τ_a`. |
| `hybrid_lyapunov_asymptotic_decay` | `[goebel2012]` (`adapted`) | Quantitative summability `∑' j, (Δ_flow j + Δ_jump j) ≤ V(x 0 0) - V_min` and vanishing of both dissipations. |

## `3.24` — Continuous/Discrete Approximation (`DiscreteContinuousApprox.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `euler_global_error_bound` | `[hairer1993]` (`adapted`) | Global `O(h)` error bound for forward Euler on `L`-Lipschitz ODEs in arbitrary real Banach spaces without `C²` assumptions. |
| `euler_uniform_convergence_tendsto` | `[hairer1993]` (`adapted`) | Uniform grid convergence of forward Euler as `h → 0⁺`. |
| `one_step_method_order_p_error_bound` | `[hairer1993]` (`adapted`) | General order-`p` one-step method global `O(h^p)` convergence from `O(h^{p+1})` local truncation error and Lipschitz stability. |
| `implicit_euler_dissipative_error_bound` | `folklore` | Global `O(h)` error bound for dissipative implicit Euler with zero exponential growth factor. |
| `discrete_shadowing_finite_horizon` | `[benaim1999]` (`adapted`) | Explicit variable-step finite-horizon pseudo-orbit shadowing bound in arbitrary real Banach spaces. |
| `shadowing_contractive_infinite_horizon` | `folklore` | Infinite-horizon global shadowing `‖x_k - y_k‖ ≤ ρ^k ‖x_0 - y_0‖ + δ / (1 - ρ)` for `ρ`-contractive maps. |

## References

New BibTeX entries added to [`docs/references.bib`](../references.bib): `goebel2012`, `hairer1993`.
Existing entries reused: `benaim1999`, `borkar1997`, `khalil2002`.
