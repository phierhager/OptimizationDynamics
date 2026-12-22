# Inexact Proximal Point, Operator Splitting, Adaptive Restart, Bregman Acceleration, and Universal Fast Gradients

This guide documents the Lean 4 formalizations completing taxonomy entries `5.17`, `5.18`, `5.20`, and `5.21` at arbitrary real Hilbert / Banach space generality without modifying shared index files or `Meta/Taxonomy.lean`.

## 5.17 — Inexact Proximal Point Methods (`HPE.lean`)

Module: [HPE.lean](../../OptimizationDynamics/Convergence/ProximalPoint/HPE.lean)

For an arbitrary real Hilbert space `H` and maximally monotone operator `A : SetValuedOperator H` with `A.zeros.Nonempty`:

- **Operator enlargement (`SetValuedOperator.enlargement`)**: Defines the $\varepsilon$-enlargement $A^\varepsilon(y) = \{v \mid \forall z\, w,\, w \in A z \Rightarrow \langle v - w, y - z\rangle \ge -\varepsilon\}$, proves monotonicity inclusion `A y ⊆ A^ε y`, and establishes weak–strong sequential closedness (`SetValuedOperator.IsMaximallyMonotone.mem_of_tendsto_enlargement`).
- **Solodov–Svaiter HPE (`IsHPESeq`, `hpe_one_step_le`, `hpe_fejer_monotone_and_step_sum`)**: Proves exact one-step Lyapunov contraction $\|x_{k+1} - z\|^2 + (1 - \sigma^2)\|y_k - x_k\|^2 \le \|x_k - z\|^2$, Fejér monotonicity relative to `A.zeros`, and summable squared displacements $\sum \|y_k - x_k\|^2 < \infty$ for all $\sigma \in [0, 1)$.
- **Weak convergence (`hpe_weak_convergence`)**: Proves weak convergence of both $(x_k)$ and $(y_k)$ to a common zero $z \in A^{-1}(0)$ alongside strong vanishing $\|y_k - x_k\| \to 0$, $\|v_k\| \to 0$, and $\varepsilon_k \to 0$ when $\lambda_k \ge c > 0$ (Solodov & Svaiter, 1999).
- **Pointwise complexity (`hpe_pointwise_best_iterate_rate`)**: Establishes an $O(1/\sqrt{N})$ dual residual and $O(1/N)$ enlargement certificate at a best iterate $k < N$ (Monteiro & Svaiter, 2010).
- **Ergodic complexity (`hpe_ergodic_rate`)**: Proves that the $\lambda$-weighted ergodic pair $(\bar y_N, \bar v_N)$ belongs to the graph of $A^{\bar\varepsilon_N}$ with $\|\bar v_N\| \le 2\|x_0 - z\| / \Lambda_N$ and $\bar\varepsilon_N \le (2 + (1 - \sigma^2)^{-1/2})^2 \|x_0 - z\|^2 / (2\Lambda_N)$, yielding $O(1/N)$ rates when $\lambda_k \ge c > 0$ (Monteiro & Svaiter, 2010).

## 5.18 — Inexact Operator Splitting (`RelativeSplitting.lean`)

Module: [RelativeSplitting.lean](../../OptimizationDynamics/Convergence/ProximalPoint/RelativeSplitting.lean)

On arbitrary real Hilbert spaces:

- **Inexact three-operator Davis–Yin splitting (`inexactDavisYin_weak_convergence`)**: Proves weak convergence to a fixed point $p$ whose shadow $J_B p$ solves $0 \in (A + B + C) p$, plus asymptotic shadow agreement $\|J_B x_n - J_A(R_{J_B} x_n - \gamma C(J_B x_n))\| \to 0$, for summable additive perturbations with $0 < \gamma < 2\beta$ (Davis & Yin, 2017).
- **Per-operator inexact Davis–Yin (`inexactDavisYin_per_operator_weak_convergence`)**: Handles separate summable evaluation errors in $J_A$, $J_B$, and $C$.
- **Unextrapolated relative-error forward–backward splitting (`IsRelErrorFBSeq`, `relErrorFB_one_step_le`, `relativeErrorForwardBackward_weak_convergence`)**: Proves weak convergence of both $(x_k)$ and $(y_k)$ to a zero of $A + F$ under the enlargement criterion $\|\lambda_k(v_k + F x_k) + y_k - x_k\|^2 + 2\lambda_k\varepsilon_k \le \sigma^2\|y_k - x_k\|^2$ with $0 < c \le \lambda_k \le b < 2\beta(1 - \sigma^2)$, recovering classical forward–backward ($\lambda_k < 2\beta$) at $\sigma = 0$.
- **Extragradient forward–backward HPE reduction (`isHPESeq_forwardBackward_extragradient`)**: Reduces extragradient forward–backward with relative error directly to `IsHPESeq`, inheriting both weak convergence and $O(1/\sqrt{N})$ / $O(1/N)$ complexity rates.

## 5.20 — Composite Accelerated Optimization (`AdaptiveRestartAndBregman.lean`)

Module: [AdaptiveRestartAndBregman.lean](../../OptimizationDynamics/Convergence/ProximalGradient/AdaptiveRestartAndBregman.lean)

- **O'Donoghue–Candès adaptive gradient-based restart (`gradientRestartTrigger`, `odonoghueCandes_step_energy_le`, `restartedFista_linear_convergence_of_pl_qg`, `gradientStep_pl_contraction`)**: On arbitrary real Hilbert spaces, formalizes the directional restart test $\langle y - x', x' - x\rangle > 0$, proves its exact composite step energy bound, and proves global linear convergence of safeguarded adaptive gradient-restarted FISTA under Polyak–Łojasiewicz and quadratic growth conditions (O'Donoghue & Candès, 2015).
- **Non-Euclidean Bregman composite acceleration (`bregmanAccelerated_one_step_le`, `mirrorDescent_bregman_objective_gap_le`)**: On arbitrary real normed/Banach spaces `E`, proves the Auslender–Teboulle / Tseng $O(L / (\sigma (N + 2)^2))$ objective gap rate for any norm-$L$-smooth convex $f$, convex $g$, and $\sigma$-strongly convex Bregman regularizer $\psi$ (Auslender & Teboulle, 2006).
- **Relative-smooth Bregman acceleration (`BregmanRegularizer.HasTriangleScalingOn`, `mirrorDescent_relative_smooth_gap_le`)**: On arbitrary real normed/Banach spaces `E`, proves the $O(c L (\gamma / (N + \gamma))^\gamma)$ rate for $L$-relatively smooth objectives under the triangle scaling property with $\gamma \in [1, 2]$ (including $O(1/(N+2)^2)$ at $\gamma = 2$; Lu, Freund & Nesterov, 2018).

## 5.21 — Universal Gradient Methods (`UniversalFastGradient.lean`)

Module: [UniversalFastGradient.lean](../../OptimizationDynamics/Convergence/ProximalGradient/UniversalFastGradient.lean)

On arbitrary real Hilbert spaces, without supplying either the Hölder exponent $\nu \in [0, 1]$ or constant $M > 0$ to the algorithm:

- **UFGM interface & estimate-sequence bound (`IsUFGMSeq`, `ufgm_objective_gap_le_weight`)**: Formalizes Tseng's single-prox form of Nesterov's Universal Fast Gradient Method (Nesterov, 2015, Section 3) and proves $G(x_N) - G(u) \le \|x_0 - u\|^2 / (2 A_N) + \varepsilon/2$.
- **Universal quadratic majorant & backtracking termination (`holderUpperModelConst`, `holder_inexact_quadratic_upper_bound`, `ufgm_exists_accepted_curvature`)**: Unifies all $\nu \in [0, 1]$ (including $\nu = 1$) and proves finite termination of geometric doubling backtracking with accepted curvature $L_j \le \max(L_0, 2 M_\nu(\varepsilon \tau_j))$.
- **Universal weight lower bound & optimal complexity (`ufgm_universal_weight_lower_bound`, `fista_universal_complexity_le`, `ufgm_universal_optimal_rate`)**: Uses concavity of $t \mapsto t^q$ with $q = (1+\nu)/(1+3\nu)$ to prove the universal lower bound on $A_N$, yielding both the universal complexity bound and the optimal accelerated objective rate $O(M \|x_0 - u\|^{1+\nu} / N^{(1+3\nu)/2})$ simultaneously across all $\nu \in [0, 1]$.

## Verification

Regression tests live in:
- [HPEAndRelativeSplitting.lean](../../OptimizationDynamicsTest/Convex/HPEAndRelativeSplitting.lean)
- [AdaptiveRestartBregmanUniversal.lean](../../OptimizationDynamicsTest/Geometry/AdaptiveRestartBregmanUniversal.lean)
