# Extended Free Energy, Free-Energy JKO Scheme, and Multidimensional Fokker–Planck Theory (`23.12`, `23.13`, `23.17`)

This guide documents the Lean 4 formalizations advancing Section 23 entries **`23.12`**, **`23.13`**, and **`23.17`** to **`Checked`** at full Polish-space and arbitrary finite-dimensional Euclidean generality.

---

## 1. Extended Free-Energy Functionals (`23.12`)

**Module**: `OptimizationDynamics/Dynamics/OptimalTransport/ExtendedFreeEnergy.lean`

Defines the extended free-energy functional on arbitrary Polish spaces `X`:
`extendedFreeEnergy V W ref β μ = ∫⁻ V dμ + (1/2) ∬⁻ W d(μ × μ) + β * klDiv μ ref`
along with its Euclidean specialization `euclideanGibbsFreeEnergy` (with reference `stdGaussian`).

- **`OptimizationDynamics.extended_interaction_energy_lower_semicontinuous`** (`folklore`):
  Weak lower semicontinuity of `μ ↦ (1/2) ∬⁻ W d(μ × μ)` on `ProbabilityMeasure X` for any lower-semicontinuous `W : X × X → ℝ≥0∞`, proved via the continuity of product law formation `continuous_probabilityMeasure_prod` and monotone Portmanteau approximation.
- **`OptimizationDynamics.donsker_varadhan_variational_formula`** (`folklore`):
  Exact Donsker–Varadhan duality `klDiv μ ref = ⨆ g : BoundedContinuousFunction X ℝ, ENNReal.ofReal (∫ g dμ - log ∫ exp g dref)` for every probability `ref` and `μ` on any metric Borel space.
- **`OptimizationDynamics.kl_div_lower_semicontinuous`** (`folklore`):
  Weak lower semicontinuity of `μ ↦ klDiv μ ref` on `ProbabilityMeasure X` derived directly from Donsker–Varadhan duality.
- **`OptimizationDynamics.kl_div_compact_sublevels`** (`folklore`):
  Weak compactness of every finite sublevel `{μ : ProbabilityMeasure X | klDiv μ ref ≤ M}` on arbitrary Polish metric spaces via Young's inequality and Prokhorov's theorem.
- **`OptimizationDynamics.kl_div_strict_convex`** (`folklore`):
  Strict linear-mixture convexity `klDiv ((1 - t) • μ₁ + t • μ₂) ref < (1 - t) * klDiv μ₁ ref + t * klDiv μ₂ ref` for distinct finite-KL distributions `μ₁ ≠ μ₂` and `t ∈ (0, 1)`.
- **`OptimizationDynamics.extended_free_energy_lsc_and_coercive`** (`[jordan1998]`, `generalizes`):
  Weak lower semicontinuity, weak compactness of finite sublevels, and uniform second-moment `P₂` coercivity (`∫⁻ dist(x, o)² dμ ≤ C`) whenever `exp(α * dist(x, o)²) ∈ L¹(ref)` for some `α > 0`. Helper `euclideanGibbsFreeEnergy_coercive_and_compact` instantiates this for `ref = stdGaussian` in any Euclidean dimension `d`.

---

## 2. Free-Energy JKO Variational Scheme (`23.13`)

**Module**: `OptimizationDynamics/Dynamics/OptimalTransport/FreeEnergyJKO.lean`

Constructs the discrete Jordan–Kinderlehrer–Otto (JKO) proximal minimization scheme in `P₂(X)` and establishes existence, discrete energy–displacement dissipation, and uniqueness:

- **`OptimizationDynamics.free_energy_jko_step_exists`** (`[jordan1998]`, `generalizes`):
  Unconditional existence of a finite-energy JKO minimizer from any `μ ∈ WassersteinTwoProbability o` (including `F(μ) = ∞`) on Polish spaces whenever `β ∈ (0, ∞)` and a finite-energy `σ ∈ P₂(X)` exists. `euclidean_gibbs_jko_step_exists` specializes this to `stdGaussian` when `V` and `W` are Gaussian-integrable.
- **`OptimizationDynamics.coercive_potential_jko_step_exists`** (`[jordan1998]`, `generalizes`):
  Existence of zero-diffusion (`β = 0`) JKO minimizers when `V` has compact sublevels `{x | V x ≤ C}`.
- **`OptimizationDynamics.free_energy_jko_dissipation_sum`** (`[jordan1998]`, `generalizes`):
  Builds the iterated trajectory `freeEnergyJKOIterate`, proves finite energy for all `n ≥ 1`, step dissipation `F(μ_{n+1}) + (1/(2τ)) W₂²(μ_{n+1}, μₙ) ≤ F(μₙ)`, and the infinite-horizon summable displacement bound `∑' k, (W₂(μ_{k+2}, μ_{k+1}))² ≤ 2 * τ * (F(μ₁)).toReal`.
- **`OptimizationDynamics.free_energy_jko_unique_of_kl`** (`[jordan1998]`, `generalizes`):
  Uniqueness of JKO minimizers for `W = 0`, `β ∈ (0, ∞)` on general pseudometric Borel spaces via linear interpolation and `kl_div_strict_convex`.
- **`OptimizationDynamics.free_energy_jko_unique_euclidean`** (`[ambrosio2008]`, `generalizes`):
  Uniqueness of `β = 0` JKO minimizers on `EuclideanSpace ℝ (Fin d)` for `μ ≪ volume` and midpoint-convex `V`, `W` via Brenier–McCann optimal transport (`brenier_mccann_existence`) and the Euclidean parallelogram identity.

---

## 3. Multidimensional Continuity & Fokker–Planck PDEs (`23.17`)

**Modules**:
- `OptimizationDynamics/Dynamics/OptimalTransport/MultidimContinuity.lean` (zero-diffusion continuity equations, `BoundedC2Test`, `fpGenerator`, `IsWeakFokkerPlanck`),
- `OptimizationDynamics/Dynamics/OptimalTransport/MultidimFokkerPlanck.lean` (Stein identity, heat & Ornstein–Uhlenbeck Fokker–Planck PDEs, Gibbs equilibrium & `W₂²` contraction).

Defines `BoundedC2Test E` (capturing both `BoundedC2Test.ofSchwartz` and `BoundedC2Test.ofHasCompactSupport`), `fpGenerator v ν φ t x = ⟪∇ φ(x), v(t, x)⟫ + ν Δ φ(x)`, and weak PDE solution predicate `IsWeakFokkerPlanck μ v ν I`.

- **`OptimizationDynamics.multidim_characteristic_continuity`** (`[ambrosio2008]`, `adapted`):
  For any dimension `d`, measurable flow `T` with locally integrable domination `∂_t T(t, x) = v(t, T(t, x))`, the pushforward curve `(T t)_# μ₀` solves `IsWeakFokkerPlanck μ v 0 I`.
- **`OptimizationDynamics.multidim_brenier_geodesic_continuity`** (`[ambrosio2008]`, `adapted`):
  For `μ₀, ν ∈ P₂(ℝ^d)` with `μ₀ ≪ volume`, the Brenier–McCann displacement interpolation `((1 - t) id + t T)_# μ₀` connects `μ₀` to `ν` with optimal cost and solves `IsWeakFokkerPlanck μ_geo v 0 univ` with Radon–Nikodym barycentric velocity `v`.
- **`OptimizationDynamics.multidim_gaussian_stein_identity`** (`[folklore]`, `exact`):
  Multidimensional Gaussian Stein/IBP identity `∫ ⟪∇ g(x₀ + σ z), z⟫ dγ_d(z) = σ ∫ Δ g(x₀ + σ z) dγ_d(z)` for arbitrary `d` and `g : BoundedC2Test E`.
- **`OptimizationDynamics.multidim_heat_fokker_planck`** (`[jordan1998]`, `adapted`):
  The Gaussian convolution flow `heatFlow μ₀ ν t = μ₀ * N(0, 2 ν t I_d)` (`ν > 0`) starts at `μ₀` and solves `IsWeakFokkerPlanck (heatFlow μ₀ ν) 0 ν (Ioi 0)`.
- **`OptimizationDynamics.multidim_langevin_fokker_planck`** (`[jordan1998]`, `adapted`):
  For any `θ > 0`, `ν > 0`, `m : E`, and `μ₀` with finite first moment, `ouFlow μ₀ m θ ν` starts at `μ₀` and solves the multidimensional overdamped Langevin Fokker–Planck PDE `IsWeakFokkerPlanck (ouFlow μ₀ m θ ν) (fun _ x ↦ -θ • (x - m)) ν (Ioi 0)`.
- **`OptimizationDynamics.multidim_langevin_gibbs_convergence`** (`[ambrosio2008]`, `adapted`):
  Proves weak Fokker–Planck stationarity of `gibbsEquilibrium m θ ν = N(m, (ν/θ) I_d)`, invariance under `ouFlow`, and exact synchronous-coupling `W₂²` exponential contraction `W₂²(ouFlow μ₀ m θ ν t, γ_∞) ≤ exp(-2 θ t) W₂²(μ₀, γ_∞)` for all `t ≥ 0`.

---

## 4. Verification & Test Suite

**Test module**: `OptimizationDynamicsTest/Transport/FreeEnergyFokkerPlanck.lean`

Verifies concrete non-vacuous instantiations of all three entries:
1. 2D quadratic potential + quadratic interaction Gibbs free energy (`lsc`, compact sublevels, `P₂` coercivity), Donsker–Varadhan duality, and strict `klDiv` mixture convexity (`test_2d_extended_free_energy_and_donsker_varadhan`, `test_kl_div_strict_convex_bool`).
2. 2D JKO existence from singular Dirac input `δ_{e₀}` (`F(μ₀) = ∞`), zero-diffusion coercive JKO existence, discrete `tsum` `W₂²` dissipation, KL uniqueness, and Brenier–McCann Euclidean uniqueness (`test_2d_jko_existence_dissipation_and_uniqueness`).
3. 2D characteristic continuity, 2D Gaussian Brenier geodesic Eulerian continuity, 2D Stein identity on `BoundedC2Test.ofSchwartz` and `BoundedC2Test.ofHasCompactSupport`, 2D heat PDE, 2D Langevin PDE, and exponential `W₂²` convergence toward 2D Gibbs equilibrium (`test_2d_continuity_and_brenier_geodesic`, `test_2d_stein_heat_langevin_and_gibbs`).
4. `#print axioms` audit confirming `[propext, Classical.choice, Quot.sound]` across all 17 `@[main_result]` theorems.
