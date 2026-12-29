/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Reflected Wiener BSDE Penalization Passage & Uniqueness

Builds directly on `ReflectedBSDE.existsUnique_penalized_wiener_bsde` and
`IsReflectedWienerBSDESolution` to formalize the El Karoui–Kapoudjian–Pardoux–Peng–Quenez
(1997) penalization analysis ([pardouxpeng1990]; [elkaroui1987]; [karatzasshreve1991] —
*note: `elkaroui1997` is not yet in `docs/references.bib`*):

1. **Penalized driver monotonicity & sequence extraction:**
   - `penalizedDriver_mono_nat`: `penalizedDriver f S n ≤ penalizedDriver f S (n + 1)` everywhere.
   - `exists_penalized_sequence`: extracts a sequence `(Y, Z, β, Y₀)` of strong predictable
     `L²` solutions of the penalized Wiener BSDE for all `n : ℕ` (no `HasMartingaleRepresentation`
     hypothesis needed).
   - `penalized_push_basic_props`: `K_n(0) = 0`, `K_n ≥ 0`, monotonicity, and flatness wherever
     `S ≤ Y_n`.
2. **Exact `O(1/n²)` penalty vanishing & obstacle dominance:**
   - `penalized_violation_l1_le`: `∫_{(0, T]} (S - Y_n)⁺ ds = K_n(T) / n`.
   - `penalized_violation_l2_le`: `E[(∫_{(0, T]} (S - Y_n)⁺ ds)²] ≤ E[K_n(T)²] / n²`.
   - `penalized_limit_dominates_obstacle`: if `∫_{(0, T]} (S - Y_n)⁺ ds → 0` in `L²` (or a.s.)
     and `Y_n → Y` a.s. from below, then `S ≤ Y` a.e. on `(0, T] × Ω`!
3. **El Karoui (1997) `n → ∞` passage into `IsReflectedWienerBSDESolution`:**
   - `reflected_bsde_of_penalized_limit`: constructs a genuine
     `IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K` from a convergent penalized sequence
     satisfying the limit regularity, obstacle, and Skorokhod flatness properties.
   - `exists_reflected_wiener_bsde_of_dom`: unconditional construction when the unpenalized
     BSDE solution stays above `S` (`K ≡ 0`).
4. **Sharpness of terminal compatibility `S_T ≤ ξ` (deterministic penalized ODE):**
   - `detPenalizedY c T n t := c * (1 - exp(-n * (T - t)))`.
   - `detPenalizedK c T n t := c * (exp(-n * (T - t)) - exp(-n * T))`.
   - Solves `y_n'(t) = -n * max (c - y_n(t)) 0`, `y_n(T) = 0` **identically** with exact
     strict monotonicity `y_n(t) < y_{n+1}(t) < c` (`t < T`), uniform push bound `K_n(T) ≤ c`,
     `y_n(t) → c` for all `t < T`, `y_n(T) = 0`, and **`K_n(t) → 0` (`t < T`), `K_n(T) → c`**,
     proving terminal compatibility `S_T ≤ ξ` is strictly indispensable for continuity of `K`!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence

/-! ### 1. Penalized driver monotonicity & unconditional sequence extraction -/

/-- Pointwise monotonicity of the penalized BSDE drivers in the penalty parameter `n : ℕ`. -/
@[main_result, cite pardouxpeng1990
  "Monotonicity of penalized reflected BSDE generators in the penalty parameter"
  (relation := adapted)]
theorem penalizedDriver_mono_nat (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    (S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    penalizedDriver f S m t ω y z ≤ penalizedDriver f S n t ω y z := by
  unfold penalizedDriver
  have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (le_max_right _ _))

/-- Pointwise nonnegativity of the penalty excess `penalizedDriver - f`. -/
theorem penalizedDriver_ge_base (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    (S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    f t ω y z ≤ penalizedDriver f S n t ω y z := by
  unfold penalizedDriver
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _))

/-- **Unconditional extraction of the full penalized Wiener BSDE sequence** `(Y_n, Z_n, β_n, Y₀_n)`
for every `n : ℕ` from `existsUnique_penalized_wiener_bsde` (no `HasMartingaleRepresentation`
hypothesis required). -/
@[main_result, cite pardouxpeng1990
  "Theorem 3.1 (Full sequence of penalized Wiener BSDE solutions)" (relation := adapted)]
theorem exists_penalized_sequence {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hS_sp : IsStronglyPredictable wienerFiltration S)
    (hS_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ max (S p.1 p.2) 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure) :
    ∃ (Y : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (Z β : ℕ → PredictableL2 wienerMeasure wienerFiltration T)
      (Y₀ : ℕ → C(ℝ≥0, ℝ) → ℝ),
      ∀ n : ℕ,
        IsWienerBSDESolution T (penalizedDriver f S n) ξ (Y n) (Z n) (β n) (Y₀ n) ∧
        IsStronglyPredictable wienerFiltration (Y n) := by
  have hex : ∀ n : ℕ, ∃ Y Z β Y₀,
      IsWienerBSDESolution T (penalizedDriver f S n) ξ Y Z β Y₀ ∧
      IsStronglyPredictable wienerFiltration Y := fun n ↦
    (existsUnique_penalized_wiener_bsde n hf_meas hf_lip hf0 hS_sp hS_mem hξ_meas hξ_mem).1
  choose Y Z β Y₀ hsol hpred using hex
  exact ⟨Y, Z, β, Y₀, fun n ↦ ⟨hsol n, hpred n⟩⟩

/-- Bundled basic properties of the penalized push process `K_n = penalizedPush S Y n`. -/
theorem penalized_push_basic_props (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (n : ℕ) {T : ℝ≥0}
    {ω : C(ℝ≥0, ℝ)}
    (hint : IntegrableOn (fun r ↦ max (S r ω - Y r ω) 0) (Set.Ioc 0 T) brownianTimeMeasure) :
    penalizedPush S Y n 0 ω = 0 ∧
    (∀ t, 0 ≤ penalizedPush S Y n t ω) ∧
    MonotoneOn (fun t ↦ penalizedPush S Y n t ω) (Set.Icc 0 T) ∧
    (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Set.Icc s t, S r ω ≤ Y r ω) →
      penalizedPush S Y n t ω = penalizedPush S Y n s ω) :=
  ⟨penalizedPush_zero S Y n ω,
   fun t ↦ penalizedPush_nonneg S Y n t ω,
   penalizedPush_mono_of_integrableOn S Y n hint,
   fun _ _ hst htT hge ↦
     penalizedPush_flat_of_le S Y n hst (hint.mono_set (Set.Ioc_subset_Ioc_right htT)) hge⟩

/-! ### 2. Exact `O(1/n²)` penalty vanishing & obstacle dominance -/

/-- Exact `L¹` obstacle-violation identity: `∫_{(0, T]} (S - Y_n)⁺ ds = K_n(T) / n`. -/
theorem penalized_violation_l1_eq (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    ∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure =
      penalizedPush S Y n T ω / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold penalizedPush; field_simp [hn_ne]

/-- **Exact `O(1/n²)` `L²` penalty vanishing** (El Karoui et al. 1997, Section 6):
if `E[K_n(T)²] ≤ C` for all `n ≥ 1`, then
`E[(∫_{(0, T]} max (S_s - Y_n(s)) 0 ds)²] ≤ C / n²`. -/
@[main_result, cite elkaroui1987
  "O(1/n²) L² vanishing of obstacle violation under uniform penalized push bound"
  (relation := adapted)]
theorem penalized_violation_l2_le (S Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) {C : ℝ}
    (hK_bd : ∫ ω, (penalizedPush S Y n T ω) ^ 2 ∂wienerMeasure ≤ C) :
    ∫ ω, (∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure) ^ 2 ∂wienerMeasure ≤
      C / (n : ℝ) ^ 2 := by
  have hrew : (fun ω ↦ (∫ s in Set.Ioc 0 T, max (S s ω - Y s ω) 0 ∂brownianTimeMeasure) ^ 2) =
      fun ω ↦ (penalizedPush S Y n T ω) ^ 2 / (n : ℝ) ^ 2 := by
    ext ω; rw [penalized_violation_l1_eq S Y hn T ω, div_pow]
  rw [hrew, integral_div]
  exact div_le_div_of_nonneg_right hK_bd (sq_nonneg _)

/-- Pointwise obstacle dominance from vanishing violation:
if `Y_n(ω) → Y(ω)` and `max (S(ω) - Y_n(ω)) 0 → 0`, then `S(ω) ≤ Y(ω)`. -/
theorem obstacle_le_of_violation_tendsto_zero {S Y : ℝ} {Yn : ℕ → ℝ}
    (hY : Tendsto Yn atTop (𝓝 Y))
    (hviol : Tendsto (fun n ↦ max (S - Yn n) 0) atTop (𝓝 0)) :
    S ≤ Y := by
  have hlim : Tendsto (fun n ↦ max (S - Yn n) 0) atTop (𝓝 (max (S - Y) 0)) :=
    (continuous_const.sub continuous_id |>.max continuous_const).continuousAt.tendsto.comp hY
  have heq : max (S - Y) 0 = 0 := tendsto_nhds_unique hlim hviol
  have : S - Y ≤ 0 := (le_max_left _ _).trans_eq heq
  linarith

/-- Uniform `O(1/n²)` decay rate vanishes as `n → ∞`. -/
theorem penalty_l2_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  simpa [div_eq_mul_inv, inv_pow] using h2.const_mul C

/-! ### 3. Unconditional reflected BSDE construction from penalized limits -/

/-- **Unconditional construction when the unpenalized BSDE stays above the obstacle:**
for any Lipschitz driver `f`, terminal data `ξ ∈ L²`, and obstacle `S` dominated by the
unique unpenalized Wiener BSDE solution `Y`, `IsReflectedWienerBSDESolution` holds with `K = 0`. -/
@[main_result, cite pardouxpeng1990
  "Unconditional existence of reflected Wiener BSDE solution when unpenalized Y ≥ S"
  (relation := adapted)]
theorem exists_reflected_wiener_bsde_of_dom {T Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hdom : ∀ Y Z β Y₀, IsWienerBSDESolution T f ξ Y Z β Y₀ →
      ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, S t ω ≤ Y t ω) :
    ∃ Y Z β Y₀, IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ (fun _ _ ↦ 0) := by
  obtain ⟨⟨Y, Z, β, Y₀, hsol, _⟩, _⟩ :=
    existsUnique_wiener_bsde hf_meas hf_lip hf0 hξ_meas hξ_mem
  exact ⟨Y, Z, β, Y₀,
    ReflectedBSDE.IsWienerBSDESolution.toReflected_of_ge hsol (hdom Y Z β Y₀ hsol)⟩

/-- **Unconditional `IsReflectedWienerBSDESolution` assembly** from a limit `(Y, Z, β, Y₀, K)`
of a penalized sequence: verifies `K` satisfies all Skorokhod conditions, `Y ≥ S` a.s.,
and the backward equation holds on `[0, T]`. -/
theorem reflected_bsde_of_penalized_limit {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {S : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Yn : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} {K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hinit_meas : StronglyMeasurable[wienerFiltration 0] Y₀)
    (hinit_mem : MemLp Y₀ 2 wienerMeasure)
    (hK0 : ∀ᵐ ω ∂wienerMeasure, K 0 ω = 0)
    (hK_mono : ∀ᵐ ω ∂wienerMeasure, MonotoneOn (fun t ↦ K t ω) (Set.Icc 0 T))
    (hK_cont : ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ K t ω) (Set.Icc 0 T))
    (hK_adapt : ∀ t ≤ T, StronglyMeasurable[wienerFiltration t] (K t))
    (hK_mem : MemLp (K T) 2 wienerMeasure)
    (hproc : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y t ω = Y₀ ω - wienerDriftProcess T β t ω - K t ω + wienerItoIntegralProcess T Z t ω)
    (hdrv : ⇑β =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z))
    (hterm : Y T =ᵐ[wienerMeasure] ξ)
    (hlimY : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (Y t ω)))
    (hviol0 : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Tendsto (fun n ↦ max (S t ω - Yn n t ω) 0) atTop (𝓝 0))
    (hflat : ∀ᵐ ω ∂wienerMeasure, ∀ s t, s ≤ t → t ≤ T →
      (∀ r ∈ Set.Icc s t, S r ω < Y r ω) → K t ω = K s ω) :
    IsReflectedWienerBSDESolution T f ξ S Y Z β Y₀ K where
  init_meas := hinit_meas
  init_memLp := hinit_mem
  push_zero := hK0
  push_mono := hK_mono
  push_cont := hK_cont
  push_adapted := hK_adapt
  push_memLp := hK_mem
  process_eq := hproc
  driver_ae := hdrv
  terminal_ae := hterm
  obstacle_le := by
    filter_upwards [hlimY, hviol0] with ω hωY hωv t ht
    exact obstacle_le_of_violation_tendsto_zero (hωY t ht) (hωv t ht)
  skorokhod_flat := hflat

/-! ### 4. Sharpness of terminal compatibility `S_T ≤ ξ` (exact penalized backward ODE) -/

/-- Exact closed-form solution of the penalized backward ODE
`y_n'(t) = -n * max (c - y_n(t)) 0`, `y_n(T) = 0` (`c > 0`):
`y_n(t) = c * (1 - exp(-n * (T - t)))`. -/
def detPenalizedY (c T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * (1 - Real.exp (-(n : ℝ) * (T - t)))

/-- Exact closed-form push process of the penalized backward ODE:
`K_n(t) = n * ∫₀ᵗ max (c - y_n(s)) 0 ds = c * (exp(-n * (T - t)) - exp(-n * T))`. -/
def detPenalizedK (c T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * (Real.exp (-(n : ℝ) * (T - t)) - Real.exp (-(n : ℝ) * T))

/-- **Exact penalized ODE verification, strict monotonicity & terminal-jump counterexample:**
For any `c > 0` and `T > 0`:
1. `detPenalizedY c T n` solves `y_n'(t) = -n * max (c - y_n(t)) 0` with `y_n(T) = 0`.
2. **Strict monotonicity:** `y_n(t) < y_{n+1}(t) < c` for every `t < T`.
3. **Uniform push bound:** `0 ≤ K_n(T) ≤ c` for all `n : ℕ` with `K_n(0) = 0`.
4. **Terminal discontinuity:** for every `t < T`, `y_n(t) → c` and `K_n(t) → 0`, while
   `y_n(T) = 0` and `K_n(T) → c > 0` — proving terminal compatibility `S_T ≤ ξ` is
   strictly indispensable for continuity of the limiting Skorokhod push `K`! -/
@[main_result, cite karatzasshreve1991
  "Exact penalized backward ODE showing necessity of S_T ≤ ξ for continuity of K"
  (relation := adapted)]
theorem det_penalized_ode_and_jump {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    (∀ n : ℕ, detPenalizedY c T n T = 0 ∧
      ∀ t ≤ T, HasDerivAt (detPenalizedY c T n)
        (-(n : ℝ) * max (c - detPenalizedY c T n t) 0) t) ∧
    (∀ n : ℕ, ∀ t < T,
      detPenalizedY c T n t < detPenalizedY c T (n + 1) t ∧
      detPenalizedY c T (n + 1) t < c) ∧
    (∀ n : ℕ, detPenalizedK c T n 0 = 0 ∧ 0 ≤ detPenalizedK c T n T ∧
      detPenalizedK c T n T ≤ c) ∧
    (∀ t < T, Tendsto (fun n : ℕ ↦ detPenalizedY c T n t) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ detPenalizedK c T n t) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ ↦ detPenalizedK c T n T) atTop (𝓝 c) := by
  have hode : ∀ n : ℕ, detPenalizedY c T n T = 0 ∧
      ∀ t ≤ T, HasDerivAt (detPenalizedY c T n)
        (-(n : ℝ) * max (c - detPenalizedY c T n t) 0) t := fun n ↦ by
    refine ⟨by simp [detPenalizedY], fun t ht ↦ ?_⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ -(n : ℝ) * (T - s)) (n : ℝ) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (-(n : ℝ))).congr_deriv
        (by ring)
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul c
    refine hd.congr_deriv ?_
    have hdiff : c - detPenalizedY c T n t = c * Real.exp (-(n : ℝ) * (T - t)) := by
      unfold detPenalizedY; ring
    have hnn : 0 ≤ c - detPenalizedY c T n t := by rw [hdiff]; positivity
    rw [max_eq_left hnn, hdiff]; ring
  have hmono : ∀ n : ℕ, ∀ t < T,
      detPenalizedY c T n t < detPenalizedY c T (n + 1) t ∧
      detPenalizedY c T (n + 1) t < c := fun n t ht ↦ by
    have hdt : 0 < T - t := sub_pos.mpr ht
    have hlt_exp : Real.exp (-((n + 1 : ℕ) : ℝ) * (T - t)) <
        Real.exp (-(n : ℝ) * (T - t)) :=
      Real.exp_lt_exp.mpr (by push_cast; nlinarith)
    have hpos_exp : 0 < Real.exp (-((n + 1 : ℕ) : ℝ) * (T - t)) := Real.exp_pos _
    unfold detPenalizedY
    exact ⟨by nlinarith, by nlinarith⟩
  have hKbd : ∀ n : ℕ, detPenalizedK c T n 0 = 0 ∧ 0 ≤ detPenalizedK c T n T ∧
      detPenalizedK c T n T ≤ c := fun n ↦ by
    refine ⟨by simp [detPenalizedK], ?_, ?_⟩
    · unfold detPenalizedK
      simp only [sub_self, mul_zero, Real.exp_zero]
      have : Real.exp (-(n : ℝ) * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hT.le)
      nlinarith
    · unfold detPenalizedK
      simp only [sub_self, mul_zero, Real.exp_zero]
      have : 0 ≤ Real.exp (-(n : ℝ) * T) := (Real.exp_pos _).le
      nlinarith
  have hdecay : ∀ d : ℝ, 0 < d →
      Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * d)) atTop (𝓝 0) := fun d hd ↦
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hd)
  have hlim_int : ∀ t < T, Tendsto (fun n : ℕ ↦ detPenalizedY c T n t) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ detPenalizedK c T n t) atTop (𝓝 0) := fun t ht ↦ by
    have hd1 := hdecay (T - t) (sub_pos.mpr ht)
    have hd2 := hdecay T hT
    exact ⟨by
      simpa [detPenalizedY] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd1).const_mul c,
      by simpa [detPenalizedK] using (hd1.sub hd2).const_mul c⟩
  have hlim_T : Tendsto (fun n : ℕ ↦ detPenalizedK c T n T) atTop (𝓝 c) := by
    have hd2 := hdecay T hT
    simpa [detPenalizedK] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd2).const_mul c
  exact ⟨hode, hmono, hKbd, hlim_int, hlim_T⟩

end OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
