# Continuous-Time Langevin Diffusions, ULA Discretization Bias, and Entropy-Regularized Mean-Field Q-Learning

This guide documents the formalizations of the three P2 entries covering constructed continuous-time Langevin sampling (`23.18`), unadjusted Langevin discretization bias (`23.19`), and entropy-regularized mean-field Q-learning (`20.15`).

## 1. Constructed Continuous-Time Langevin Diffusion and Invariant Gibbs Measure (`23.18`)

- **Module:** `OptimizationDynamics.Transport.LangevinDiffusion`
- **Regression tests:** `OptimizationDynamicsTest.LangevinDiffusion`

### Construction and SDE Verification

Given mean $m \in \mathbb{R}$, standard deviation $s \in \mathbb{R}_{\ge 0}$, and initial point $x_0 \in \mathbb{R}$, we define the drift `langevinDrift m s x = (x - m) / s ^ 2` (matching `HasDerivAt (GaussianSampling.potential m s) (langevinDrift m s x) x` in `hasDerivAt_potential`) and construct the continuous-path Ornstein–Uhlenbeck / overdamped Langevin solution `langevinDiffusion m s x₀ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ` directly over canonical Wiener measure `wienerMeasure`:

$$X_t(\omega) = m + e^{-t/s^2}(x_0 - m) + \sqrt{2}\, e^{-t/s^2} \int_0^t e^{u/s^2}\, d\omega_u,$$

where the stochastic integral is realized pathwise for every continuous path $\omega \in C(\mathbb{R}_{\ge 0}, \mathbb{R})$ via integration by parts (`ouNoiseIntegral` and `ouNoiseTerm`), avoiding any nonconstructive martingale-problem assumption.

### Main Theorems (`23.18`)

- `langevinDiffusion_continuous` / `langevinDiffusion_stronglyAdapted`: every sample path is continuous in $t \ge 0$, and the process is strongly adapted to the canonical Wiener filtration `wienerFiltration`.
- `langevinDiffusion_sde`: `wienerMeasure`-almost surely, for all $t \ge 0$,
  $$X_t(\omega) = x_0 - \int_0^t \frac{X_u(\omega) - m}{s^2}\,du + \sqrt{2}\,\omega(t).$$
- `langevinDiffusion_unique`: pathwise uniqueness via Gronwall's inequality among all continuous processes satisfying the same integral equation driven by $\omega$.
- `langevinDiffusion_hasLaw`: for $s \neq 0$, exact Gaussian marginal law
  $$\mathcal{L}(X_t) = \mathcal{N}\!\left(m + e^{-t/s^2}(x_0 - m),\; s^2(1 - e^{-2t/s^2})\right).$$
- `langevinKernel_comp` / `langevinKernel_gibbs_invariant`: the Markov transition kernel `langevinKernel m s t` forms a semigroup (`langevinKernel m s t₁ ∘ₖ langevinKernel m s t₂ = langevinKernel m s (t₁ + t₂)`, `langevinKernel_zero`) for which `GaussianSampling.gibbs m s` is an exact invariant measure.
- `langevinKernel_wassersteinTwoCost_le` / `langevinKernel_dirac_wassersteinTwoCost_le` / `langevinKernel_weak_convergence`: exponential $W_2^2$ contraction $W_2^2(P_t \mu, \pi) \le e^{-2t/s^2} W_2^2(\mu, \pi)$ for every initial probability $\mu$ (and $e^{-2t/s^2}((x_0 - m)^2 + s^2)$ from $\delta_{x_0}$), implying weak convergence $(P_t(x_0)) \to \pi$ as $t \to \infty$.

## 2. Unadjusted Langevin (ULA) Discretization Bias (`23.19`)

- **Module:** `OptimizationDynamics.Transport.LangevinDiscretization`
- **Regression tests:** `OptimizationDynamicsTest.LangevinDiscretization`

### ULA Markov Kernel and Biased Stationary Law

Reusing `OptimizationDynamics.langevinStep` from `OptimizationDynamics.Dynamics.Langevin` with `langevinGrad m s x = (x - m) / s^2` (`hasDerivAt_potential_eq_grad`), we construct the one-step ULA Markov kernel `ulaKernel m s h` driven by Gaussian noise $\mathcal{N}(0, 2h)$. For $s \neq 0$ and $0 < h < 2 s^2$, its discrete invariant distribution is the Gaussian `ulaInvariant m s h = gaussianReal m (ulaVar s h)` with inflated variance

$$\sigma_h^2 = \frac{s^2}{1 - h / (2 s^2)} > s^2.$$

### Main Theorems (`23.19`)

- `ulaKernel_invariant`: exact invariance `ulaKernel m s h ∘ₘ ulaInvariant m s h = ulaInvariant m s h`.
- `ulaMarginal_wassersteinTwoEDist_ulaInvariant_le`: geometric $W_2$ mixing of the $n$-step trajectory marginal `ulaMarginal m s h μ n` to `ulaInvariant m s h` at rate $|1 - h / s^2|^n$.
- `ulaInvariant_gibbs_wassersteinTwoCost_eq` / `ulaInvariant_gibbs_wassersteinTwoCost_le` / `ulaInvariant_gibbs_wassersteinTwoEDist_le`: exact squared $W_2$ bias formula
  $$W_2^2(\pi_h, \pi) = s^2 \left(\frac{1}{\sqrt{1 - h/(2s^2)}} - 1\right)^2$$
  and linear step-size bound $W_2(\pi_h, \pi) \le h / (\sqrt{2}\, s)$ for $h \le s^2$, vanishing as $h \to 0$ (`ulaInvariant_gibbs_wassersteinTwoEDist_tendsto_zero`).
- `ulaInvariant_gibbs_wassersteinTwoEDist_pos`: explicit positive lower bound $W_2(\pi_h, \pi) \ge h / (4s)$ for $0 < h < 2s^2$, proving `ulaInvariant m s h ≠ GaussianSampling.gibbs m s`.
- `ula_gibbs_wassersteinTwoEDist_le`: nonasymptotic ULA-to-Gibbs bound combining geometric mixing and the $O(h)$ asymptotic bias.
- `ula_vs_langevinDiffusion_wassersteinTwoEDist_le`: uniform-in-$n$ finite-horizon $W_2$ discretization comparison between $n$-step ULA from $\delta_{x_0}$ and the continuous-time diffusion marginal `langevinKernel m s (n * h) x₀`, giving $O(h)$ mean bias and $O(\sqrt{h})$ total $W_2$ error.

## 3. Entropy-Regularized Mean-Field Q-Learning (`20.15`)

- **Modules:**
  - `OptimizationDynamics.Game.MeanField.FiniteQLearning` (soft Bellman / mean-field operator, Banach regularized MFE construction, Gibbs optimality and $\varepsilon$-Nash guarantees)
  - `OptimizationDynamics.Convergence.MeanField.FiniteQLearning` (deterministic Q-iteration and stochastic mean-field Q-learning convergence)
- **Regression tests:** `OptimizationDynamicsTest.MeanFieldQLearning`

### Model, Regularized Bellman Operator, and Equilibrium

For a discounted `FiniteMeanFieldGame S A` with coupling `G.coupling` ($L_c$-Lipschitz in supremum norm), initial distribution $\mu \in \Delta(S)$, and temperature $\tau > 0$, we define:
- Boltzmann softmax policy `softmaxPolicy τ Q` and log-sum-exp soft value `softStateValue τ Q s = -τ log ∑_a exp(-Q(s,a)/τ)`,
- induced discounted occupancy population `G.inducedPopulation μ τ Q`,
- coupled mean-field soft Bellman operator `G.mfSoftBellman μ τ Q := (G.frozenMDP (G.inducedPopulation μ τ Q)).actionValue (softStateValue τ Q)`.

When the explicit contraction modulus `q = G.mfSoftContractionModulus τ Lc := γ + 2 γ Lc / (τ (1 - γ)^2) < 1`, `mfSoftBellman_contracting` proves `ContractingWith` in the supremum norm, yielding unique fixed point `regMFEQ`, equilibrium softmax policy `regMFEPolicy`, and self-consistent population `regMFEPopulation`.

### Main Theorems (`20.15`)

- `regMFE_regularized_optimal_and_epsilon_nash`: proves both (i) exact KL / Gibbs optimality of `regMFEPolicy` for `entropyMDP (G.frozenMDP mStar) τ piStar` among all stationary randomized policies, and (ii) that `regMFEPolicy` is an $\varepsilon$-Nash equilibrium against every unregularized full-history deviation $\sigma$ with explicit gap $\varepsilon = \tau (\max_s \log |A_s|) / (1 - \gamma)$.
- `mfQIteration_last_iterate_convergence`, `mfQIteration_error_le`, `mfQIteration_policy_l1_error_le`, `mfQIteration_population_error_le`: geometric $O(q^n)$ convergence of deterministic mean-field soft Q-iteration for Q-tables, statewise $\ell_1$ policies, and populations.
- `stochasticMFQ_almost_sure_convergence`: almost-sure last-iterate convergence of stochastic mean-field Q-learning
  $$Q_{n+1}(s, a) = (1 - \alpha_n) Q_n(s, a) + \alpha_n \bigl((T_{\mathrm{MF}} Q_n)(s, a) + \xi_n(s, a)\bigr)$$
  under standard Robbins–Monro step sizes ($\sum \alpha_n = \infty$, $\sum \alpha_n^2 < \infty$) and ONLY the supremum-norm contraction $q < 1$, via residual-noise splitting combining `robbinsMonro_almost_sure_convergence` with a contraction-relaxation lemma.
- `stochasticMFQ_mean_square_rate`: $O(1 / (n + 1))$ expected squared Q-error bound under `robbinsMonroStrongStep` when $\sqrt{|S \times A|}\, q < 1$, deduced from `robbinsMonro_mean_square_rate` via Euclidean embedding.

## 4. Verification

```bash
lake build --wfail \
  OptimizationDynamics.Transport.LangevinDiffusion \
  OptimizationDynamics.Transport.LangevinDiscretization \
  OptimizationDynamics.Game.MeanField.FiniteQLearning \
  OptimizationDynamics.Convergence.MeanField.FiniteQLearning \
  OptimizationDynamicsTest.LangevinDiffusion \
  OptimizationDynamicsTest.LangevinDiscretization \
  OptimizationDynamicsTest.MeanFieldQLearning
```
