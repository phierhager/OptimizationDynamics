# Mechanism Design, Auction Theory, and Equilibrium Sensitivity (`10.24`–`10.26`)

This note documents the modules that upgrade entries `10.24`, `10.25`, and `10.26` from `Partial`
to `Checked`. All results build on `OptimizationDynamics.Game.MechanismAndAuction`,
`OptimizationDynamics.Game.EquilibriumSensitivity`, and `OptimizationDynamics.VI.Perturbation`
without modifying any existing library or registry file.

## Modules

- [`OptimizationDynamics/Game/MechanismDesignAdvanced.lean`](../../OptimizationDynamics/Game/MechanismDesignAdvanced.lean) (`10.24`)
- [`OptimizationDynamics/Game/AuctionExtensions.lean`](../../OptimizationDynamics/Game/AuctionExtensions.lean) (`10.25`)
- [`OptimizationDynamics/Game/EquilibriumSensitivityAdvanced.lean`](../../OptimizationDynamics/Game/EquilibriumSensitivityAdvanced.lean) (`10.26`)
- [`OptimizationDynamicsTest/Game/MechanismAuctionSensitivityChecked.lean`](../../OptimizationDynamicsTest/Game/MechanismAuctionSensitivityChecked.lean) (concrete non-vacuous witnesses and `#print axioms` checks)

## `10.24` — Mechanism Design (`MechanismDesignAdvanced.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `revelation_principle_bic_kernel` | `[myerson1981]` (`adapted`) | Arbitrary index type `ι` (no `Fintype`), arbitrary measurable type spaces `(Θ j)`, arbitrary Markov belief kernels `κ i : Kernel (Θ i) (∀ j, Θ j)`. |
| `revelation_principle_bic_exante` | `[myerson1981]` (`adapted`) | Arbitrary prior measure `μ` on `(∀ j, Θ j)` against arbitrary deviation maps `δ : Θ i → M i`. |
| `milgrom_segal_envelope` | `[milgrom2002]` (`adapted`) | Arbitrary choice set `X` (no topology, compactness, or convexity). Uses uniform bound `|du t x| ≤ B` on `[a, b]` to obtain Lipschitz continuity of `V`, a.e. differentiability, and exact identity `V t - V a = ∫ s in a..t, du s (xStar s)` via `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`. No separate measurability hypothesis on `s ↦ du s (xStar s)` is required. |
| `myerson_ironed_virtual_surplus_le` | `[myerson1981]` (`adapted`) | Non-regular distributions in value space via a Riemann–Stieltjes Abel summation-by-parts limit on `[a, b]` against any `φbar` with cumulative difference `Δ v = ∫ r in a..v, (φ r - φbar r) * f r ≥ 0` and `Δ b = 0`. Requires only `MonotoneOn x (Icc a b)` (no differentiability of `x`). |
| `myerson_ironing_optimal_mechanism` | `[myerson1981]` (`adapted`) | Global revenue optimality of the ironed threshold auction `xStar v = if 0 ≤ φbar v then 1 else 0` among all single-parameter IC, IR mechanisms with `x v ∈ [0, 1]` and `p a - a * x a ≤ 0`, assuming nondecreasing `φbar` and equality at `xStar`. |
| `taxation_principle` | `[rochet1987]` (`adapted`) | Exact equivalence between IC and existence of a menu tariff `T : X → ℝ` on arbitrary sets `Θ, X`. |
| `rochet_ic_iff_cyclical_monotone` | `[rochet1987]` (`adapted`) | Exact equivalence between implementability and cyclical monotonicity on any nonempty `Θ` and arbitrary `X`, with zero topological or convexity assumptions. |
| `multidim_ic_iff_convex_subgradient` | `[rochet1987]` (`adapted`) | Exact equivalence between IC of `x : E → StrongDual ℝ E` on a convex subset `S` of an arbitrary real normed space `E` and existence of a convex potential whose subgradients on `S` match `x`. |

## `10.25` — Auction Theory (`AuctionExtensions.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `all_pay_auction_equilibrium_and_revenue` | `[myerson1981]` (`adapted`) | General `n`-bidder symmetric all-pay auction on `[a, b]` with CDF `F` and continuous density `f`: IC, interim IR, exact payment equality, and expected revenue equivalence to second-price auctions. |
| `uniform_two_bidder_all_pay_eq_second_revenue` | `folklore` | Explicit two-bidder `Uniform[0, 1]` all-pay bid `v² / 2` achieving total expected revenue `1 / 3`, matching the Vickrey second-price auction. |
| `multi_unit_vickrey_dsic_efficient_ir` | `[vickrey1961]` (`adapted`) | Arbitrary `k : ℕ` identical units and finite bidder set `ι` with unit-demand valuations: DSIC, social efficiency, no positive transfers for nonnegative bids, and IR via the threshold-cardinality `(k + 1)`-st price `multiUnitPrice`. |
| `multi_unit_revenue_equivalence` | `[myerson1981]` (`adapted`) | Symmetric single-parameter `k`-unit mechanisms with matching interim winning probability and lowest-type payment yield identical payments and expected revenue. |
| `combinatorial_vcg_dsic_ir_npt` | `[clarke1971]` (`adapted`) | Clarke–VCG truthfulness, no positive transfers, and IR over pairwise-disjoint bundle allocations `CombAlloc ι G`. |
| `combinatorial_vcg_in_core_of_coalitional_submodular` | `[ausubel2002]` (`adapted`) | Core membership (IR, nonnegative revenue, budget balance, and no blocking coalition) for combinatorial VCG under the bidders-are-substitutes coalitional submodularity inequality. |
| `cremer_mclean_full_surplus_extraction` | `[cremer1988]` (`adapted`) | Finite bidders and types with linearly independent conditional belief rows (`vecMul · (π i)` injective): constructs side-bet lotteries via finite-dimensional duality yielding exact BIC, exact zero interim rent, and 100% expected surplus extraction. |

## `10.26` — Equilibrium Sensitivity (`EquilibriumSensitivityAdvanced.lean`)

| Theorem | Citation | Scope & mathematical boundary |
|---|---|---|
| `game_robinson_strong_regularity` | `[robinson1980]` (`adapted`) | Parametric differentiable games on arbitrary real Banach spaces `E i` (no finite dimension or global strong monotonicity): locally unique Lipschitz Nash equilibrium branch with explicit modulus `κ / (1 - κ * ε) * L_p`. |
| `game_metric_regularity_sensitivity` | `[robinson1976]` (`adapted`) | Metric regularity and Aubin Lipschitz-like property of Nash equilibrium inclusions under Robinson's algebraic-interior condition on closed convex-graph multifunctions in arbitrary Banach spaces. |
| `game_equilibrium_distance_of_metric_regularity` | `[facchinei2004]` (`adapted`) | Quantitative distance bound `infDist x' {x | -G.operator x ∈ M x} ≤ κ * ‖G.operator x' - G'.operator x'‖` for any perturbed equilibrium `x'` near `x₀` under `HasMetricRegularityAt`. |
| `game_equilibrium_weak_stability_of_mosco` | `[mosco1969]` (`adapted`) | Weak cluster points of equilibria of merely monotone moving-set Nash games along Mosco-converging strategy sets solve the limit game. |
| `vi_unconstrained_fderiv_sensitivity` | `[robinson1980]` (`adapted`) | Banach-space implicit-function theorem yielding a local branch solving `F (p, x p) = 0` with exact Fréchet derivative `-(DF_x⁻¹ ∘ DF_p)`. |
| `game_comparative_statics_fderiv` | `[robinson1980]` (`adapted`) | Exact Fréchet comparative statics `D_p x*(p₀) = -(DF_x⁻¹ ∘ DF_p)` for unconstrained parametric Banach-space Nash games. |
| `vi_directional_sensitivity_hilbert` | `[facchinei2004]` (`adapted`) | Norm convergence of `(x t - x₀) / t → dStar` as `t → 0⁺` to the linearized critical-cone VI solution on arbitrary real Hilbert spaces without finite dimension or strict complementarity. |

## References

New BibTeX entries added to [`docs/references.bib`](../references.bib):
`ausubel2002`, `clarke1971`, `cremer1988`, `milgrom2002`, `myerson1981`, `rochet1987`, `vickrey1961`.
Existing entries reused: `facchinei2004`, `mosco1969`, `robinson1976`, `robinson1980`.
