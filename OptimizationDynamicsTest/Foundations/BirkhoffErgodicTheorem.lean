/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.NormNum
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.BirkhoffErgodicTheorem

/-!
# Tests for von Neumann, Hopf–Garsia, and Birkhoff–Khinchin Ergodic Theorems

1. **`ergodic_add_irrational_addCircle`**: for any `Irrational α`, rotation
   `x ↦ x + (α : AddCircle (1 : ℝ))` is `Ergodic` with respect to `AddCircle.haarAddCircle`
   (proved directly via Fourier coefficients `fourierCoeff` and `hasSum_sq_fourierCoeff`).
2. **`weyl_equidistribution_ae`**: applying `birkhoff_ergodic_ae_const` to irrational rotation
   on `AddCircle (1 : ℝ)` gives a.e. equidistribution for all `Integrable g haarAddCircle`.
3. **`birkhoff_id_bool_non_ergodic`**: non-ergodic identity map on `Bool` with uniform probability
   measure, where `gStar = g` strictly differs from `∫ g`.
4. **`von_neumann_contraction_and_shift`**: on `lp (fun _ : ℕ ↦ ℂ) 2`, verifies
   `von_neumann_mean_ergodic` for both the strict contraction `T x = (1 / 2) • x` and the
   unilateral right shift `S` (`S x 0 = 0`, `S x (n + 1) = x n`) — Cesàro averages converge to `0`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace OptimizationDynamics.Test.Foundations.BirkhoffErgodicTheorem

open OptimizationDynamics.Foundations.MeasureTheory.BirkhoffErgodicTheorem

/-- **Irrational Rotation on `AddCircle (1 : ℝ)` is Ergodic** under normalized Haar measure
`AddCircle.haarAddCircle` (proved via Fourier modes `e^{2 π i k x}`). -/
theorem ergodic_add_irrational_addCircle {α : ℝ} (hα : Irrational α) :
    Ergodic (fun x : AddCircle (1 : ℝ) ↦ x + (α : AddCircle (1 : ℝ)))
      (@AddCircle.haarAddCircle 1 _) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let μ : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 _
  let f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun x ↦ x + (α : AddCircle (1 : ℝ))
  have hmp : MeasurePreserving f μ μ :=
    measurePreserving_add_right μ (α : AddCircle (1 : ℝ))
  refine ⟨hmp, ⟨fun s hs hinv ↦ eventuallyEmptyOrUniv_iff'.mpr ?_⟩⟩
  let φ : AddCircle (1 : ℝ) → ℂ := s.indicator fun _ ↦ (1 : ℂ)
  have hφ_mem : MemLp φ 2 μ := by
    refine MemLp.of_bound (aestronglyMeasurable_const.indicator hs) 1 ?_
    exact Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [φ, hx]
  have hcoeff_eq : ∀ k : ℤ, fourierCoeff φ k = fourier (-k) (α : AddCircle (1 : ℝ)) *
      fourierCoeff φ k := fun k ↦ by
    have hcomp : ∀ x : AddCircle (1 : ℝ), φ (f x) = φ x := fun x ↦ by
      have hiff : f x ∈ s ↔ x ∈ s := by
        change x ∈ f ⁻¹' s ↔ x ∈ s
        rw [hinv]
      by_cases hx : x ∈ s <;> simp [φ, hx, hiff.mpr, hiff.not.mpr]
    have hfm : AEStronglyMeasurable (fun x : AddCircle (1 : ℝ) ↦ fourier (-k) x • φ x) μ :=
      (fourier (-k)).continuous.aestronglyMeasurable.smul hφ_mem.aestronglyMeasurable
    have hmap : ∫ x, fourier (-k) (f x) • φ (f x) ∂μ = ∫ x, fourier (-k) x • φ x ∂μ := by
      have h := MeasureTheory.integral_map (μ := μ) (φ := f)
        (f := fun x : AddCircle (1 : ℝ) ↦ fourier (-k) x • φ x)
        hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hfm)
      rw [hmp.map_eq] at h
      exact h.symm
    calc fourierCoeff φ k
        = ∫ x, fourier (-k) x • φ x ∂μ := rfl
      _ = ∫ x, fourier (-k) (f x) • φ (f x) ∂μ := hmap.symm
      _ = ∫ x, fourier (-k) (α : AddCircle (1 : ℝ)) * (fourier (-k) x • φ x) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hcomp x]
          simp only [f, fourier_apply, smul_eq_mul, smul_add,
            AddCircle.toCircle_add, Circle.coe_mul]
          ring
      _ = fourier (-k) (α : AddCircle (1 : ℝ)) * fourierCoeff φ k := by
          rw [integral_const_mul]; rfl
  have hcoeff_zero : ∀ k : ℤ, k ≠ 0 → fourierCoeff φ k = 0 := fun k hk ↦ by
    have hne : fourier (-k) (α : AddCircle (1 : ℝ)) ≠ 1 := by
      intro h1
      have heq : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (α : ℂ) /
          ((1 : ℝ) : ℂ)) = 1 :=
        (fourier_coe_apply (T := (1 : ℝ))).symm.trans h1
      rw [Complex.ofReal_one, div_one, Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      have hreal : ((-k : ℤ) : ℂ) * (α : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * (Real.pi : ℂ) * Complex.I * (((-k : ℤ) : ℂ) * (α : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (α : ℂ) := by ring
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
          _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
      have hr : (-k : ℝ) * α = (m : ℝ) := by exact_mod_cast hreal
      have hk0 : (-k : ℝ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hk)
      exact hα ⟨(m : ℚ) / (-k : ℚ), by push_cast; field_simp [hk0]; linarith⟩
    have := hcoeff_eq k
    have hfac : (1 - fourier (-k) (α : AddCircle (1 : ℝ))) * fourierCoeff φ k = 0 := by
      linear_combination this
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)
  -- Parseval: `φ =ᵐ[μ] const (fourierCoeff φ 0)`.
  let ψ : AddCircle (1 : ℝ) → ℂ := fun x ↦ φ x - fourierCoeff φ 0
  have hψ_mem : MemLp ψ 2 μ := hφ_mem.sub (memLp_const _)
  have hψ_coeff : ∀ k : ℤ, fourierCoeff ψ k = 0 := fun k ↦ by
    have hfour_int : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (-k) x) μ :=
      (fourier (-k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hf_int : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (-k) x • φ x) μ :=
      hfour_int.norm.mono'
        ((fourier (-k)).continuous.aestronglyMeasurable.smul hφ_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          have hφ1 : ‖φ x‖ ≤ 1 := by by_cases hx : x ∈ s <;> simp [φ, hx]
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) hφ1)
    have hc_int :
        Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (-k) x • fourierCoeff φ 0) μ := by
      simpa [smul_eq_mul] using hfour_int.mul_const (fourierCoeff φ 0)
    have hsub : fourierCoeff ψ k =
        fourierCoeff φ k - fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k := by
      change ∫ x : AddCircle (1 : ℝ), fourier (T := 1) (-k) x • (φ x - fourierCoeff φ 0) ∂μ =
        (∫ x : AddCircle (1 : ℝ), fourier (T := 1) (-k) x • φ x ∂μ) -
        ∫ x : AddCircle (1 : ℝ), fourier (T := 1) (-k) x • fourierCoeff φ 0 ∂μ
      simp_rw [smul_sub]
      exact integral_sub hf_int hc_int
    rw [hsub]
    by_cases hk : k = 0
    · subst hk; simp [fourierCoeff]
    · rw [hcoeff_zero k hk, zero_sub, neg_eq_zero]
      set t : ℝ := 1 / (2 * (k : ℝ))
      have hmpt : MeasurePreserving
          (fun x : AddCircle (1 : ℝ) ↦ x + (t : AddCircle (1 : ℝ))) μ μ :=
        measurePreserving_add_right μ (t : AddCircle (1 : ℝ))
      have hfm : AEStronglyMeasurable
          (fun x : AddCircle (1 : ℝ) ↦ fourier (T := 1) (-k) x • fourierCoeff φ 0) μ :=
        (fourier (T := 1) (-k)).continuous.aestronglyMeasurable.smul aestronglyMeasurable_const
      have hmap : ∫ x : AddCircle (1 : ℝ),
            fourier (T := 1) (-k) (x + (t : AddCircle (1 : ℝ))) • fourierCoeff φ 0 ∂μ =
          ∫ x : AddCircle (1 : ℝ), fourier (T := 1) (-k) x • fourierCoeff φ 0 ∂μ := by
        have h := MeasureTheory.integral_map (μ := μ)
          (φ := fun x : AddCircle (1 : ℝ) ↦ x + (t : AddCircle (1 : ℝ)))
          (f := fun x : AddCircle (1 : ℝ) ↦ fourier (T := 1) (-k) x • fourierCoeff φ 0)
          hmpt.measurable.aemeasurable (hmpt.map_eq.symm ▸ hfm)
        rw [hmpt.map_eq] at h
        exact h.symm
      have hneg1 : fourier (T := 1) (-k) (t : AddCircle (1 : ℝ)) = -1 := by
        rw [fourier_coe_apply (T := (1 : ℝ))]
        have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hexp : 2 * ↑Real.pi * Complex.I * ↑(-k) * ↑t / ↑(1 : ℝ) = -(↑Real.pi * Complex.I) := by
          dsimp [t]; push_cast; field_simp [hk0]
        rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have hself : fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k =
          -fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k := by
        calc fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k
            = ∫ x : AddCircle (1 : ℝ), fourier (T := 1) (-k) x • fourierCoeff φ 0 ∂μ := rfl
          _ = ∫ x : AddCircle (1 : ℝ),
                fourier (T := 1) (-k) (x + (t : AddCircle (1 : ℝ))) • fourierCoeff φ 0 ∂μ :=
              hmap.symm
          _ = ∫ x : AddCircle (1 : ℝ),
                -(fourier (T := 1) (-k) x • fourierCoeff φ 0) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              have hmul : fourier (T := 1) (-k) (x + (t : AddCircle (1 : ℝ))) =
                  fourier (T := 1) (-k) x * fourier (T := 1) (-k) (t : AddCircle (1 : ℝ)) := by
                simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
              dsimp only
              rw [hmul, hneg1, mul_neg, mul_one, neg_smul]
          _ = -fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k := integral_neg _
      have h2 : (2 : ℂ) * fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ fourierCoeff φ 0) k = 0 := by
        linear_combination hself
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hψ_zero : ψ =ᵐ[μ] 0 := by
    have hp := hasSum_sq_fourierCoeff (hψ_mem.toLp ψ)
    have hsum0 : ∑' k : ℤ, ‖fourierCoeff (hψ_mem.toLp ψ) k‖ ^ 2 = 0 := by
      have : ∀ k : ℤ, fourierCoeff (hψ_mem.toLp ψ) k = 0 := fun k ↦ by
        have heq : fourierCoeff (hψ_mem.toLp ψ) k = fourierCoeff ψ k :=
          integral_congr_ae (hψ_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx])
        rw [heq, hψ_coeff k]
      simp [this]
    have hnorm0 : ∫ x, ‖ψ x‖ ^ 2 ∂μ = 0 := by
      have := hp.tsum_eq
      rw [hsum0] at this
      rw [← this.symm]
      exact integral_congr_ae (hψ_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx])
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hψ_mem.integrable_norm_pow (by norm_num))).mp hnorm0
    filter_upwards [hae] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  -- Since `φ = 1_s` takes only values `0` and `1`, `const` must be `0` or `1`!
  set c : ℂ := fourierCoeff φ 0
  have hφ_c : φ =ᵐ[μ] fun _ ↦ c := hψ_zero.mono fun x hx ↦ sub_eq_zero.mp hx
  by_cases hc : c = 0
  · left
    have h0 : ∀ᵐ x ∂μ, x ∉ s := hφ_c.mono fun x hx hxs ↦ by
      simp [φ, hxs, hc] at hx
    exact ae_eq_empty.mpr (by simpa [not_not] using ae_iff.mp h0)
  · right
    have hne : {x : AddCircle (1 : ℝ) | φ x = c}.Nonempty := by
      by_contra hempty
      have h0 : μ univ = 0 := by
        have hcomp : μ {x : AddCircle (1 : ℝ) | φ x = c}ᶜ = 0 := ae_iff.mp hφ_c
        rw [show {x : AddCircle (1 : ℝ) | φ x = c}ᶜ = univ by
          ext x; simpa using fun h ↦ hempty ⟨x, h⟩] at hcomp
        exact hcomp
      exact (by simp : (μ univ : ℝ≥0∞) ≠ 0) h0
    obtain ⟨x₀, hx₀⟩ := hne
    have hc1 : c = 1 := by
      by_cases hxs : x₀ ∈ s
      · simpa [φ, hxs] using hx₀.symm
      · exfalso; exact hc (by simpa [φ, hxs] using hx₀.symm)
    have h1 : ∀ᵐ x ∂μ, x ∈ s := hφ_c.mono fun x hx ↦ by
      by_contra hxs; simp [φ, hxs, hc1] at hx
    exact ae_eq_univ.mpr (ae_iff.mp h1)

/-- **Weyl Equidistribution (a.e. form)**: for any irrational `α` and any `g ∈ L¹(AddCircle 1)`,
time averages along the irrational rotation converge a.e. to `∫ g ∂haarAddCircle`. -/
theorem weyl_equidistribution_ae {α : ℝ} (hα : Irrational α)
    {g : AddCircle (1 : ℝ) → ℝ} (hg : Integrable g (@AddCircle.haarAddCircle 1 _)) :
    ∀ᵐ x ∂(@AddCircle.haarAddCircle 1 _),
      Tendsto (fun n ↦ birkhoffAverage ℝ (fun y : AddCircle (1 : ℝ) ↦ y + (α : AddCircle (1 : ℝ)))
        g n x) atTop (𝓝 (∫ y, g y ∂(@AddCircle.haarAddCircle 1 _))) :=
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  birkhoff_ergodic_ae_const (ergodic_add_irrational_addCircle hα) hg

/-- **Non-ergodic sharpness witness**: for `f = id` on `Bool` with uniform probability measure
`μ = (1/2) δ_true + (1/2) δ_false`, `birkhoffAverage ℝ id g n x = g x` for all `n ≥ 1`, so the
Birkhoff limit `gStar = g` is strictly non-constant (`g true = 1 ≠ 1/2 = ∫ g`). -/
theorem birkhoff_id_bool_non_ergodic :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∀ n : ℕ, 1 ≤ n → ∀ b : Bool, birkhoffAverage ℝ id g n b = g b) ∧
    ∫ b, g b ∂μ = 1 / 2 ∧
    g true ≠ ∫ b, g b ∂μ := by
  intro μ g
  have hI : ∫ b, g b ∂μ = 1 / 2 := by
    have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp : ‖g true‖ₑ < ⊤)).smul_measure (by norm_num)
    have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp : ‖g false‖ₑ < ⊤)).smul_measure (by norm_num)
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
        from rfl,
        integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
    simp [g]
  refine ⟨fun n hn b ↦ ?_, hI, ?_⟩
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [birkhoffAverage, birkhoffSum, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn0]
  · rw [hI]; simp [g]

/-- Coordinate map of the unilateral right shift on `ℕ → ℂ`. -/
def shiftFun (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => x k

/-- `shiftFun` preserves `ℓ²(ℕ, ℂ)` membership. -/
lemma shiftFun_mem (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
  exact (summable_nat_add_iff 1).mp (by simpa [shiftFun] using hx)

/-- Unilateral right shift on `ℓ²(ℕ, ℂ)`: `(rightShift x) 0 = 0`, `(rightShift x) (n + 1) = x n`. -/
noncomputable def rightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftFun x, shiftFun_mem x⟩
      map_add' := fun x y ↦ by
        ext n
        change shiftFun (⇑x + ⇑y) n = shiftFun x n + shiftFun y n
        cases n <;> simp [shiftFun]
      map_smul' := fun c x ↦ by
        ext n
        change shiftFun (c • ⇑x) n = c * shiftFun x n
        cases n <;> simp [shiftFun] }
    1 fun x ↦ by
      rw [one_mul]
      set y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftFun x, shiftFun_mem x⟩
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq : ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
        have hs : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
          (memℓp_gen_iff hp).mp y.2
        rw [hs.tsum_eq_zero_add]
        simp [y, shiftFun]
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hsq.le

/-- **von Neumann Mean Ergodic Theorem on `ℓ²(ℕ, ℂ)`**: for both the strict contraction
`T x = (1 / 2) • x` and the unilateral right shift `rightShift`,
`ker (1 - ·) = ⊥` and Cesàro averages converge in norm to `0` for every `x : ℓ²(ℕ, ℂ)`. -/
theorem von_neumann_contraction_and_shift (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n,
      (((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))^[k] x))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, rightShift^[k] x)
      atTop (𝓝 0) := by
  constructor
  · set T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _
    have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound T zero_le_one fun y ↦ by
      change ‖(1 / 2 : ℂ) • y‖ ≤ 1 * ‖y‖
      rw [norm_smul, one_mul]; norm_num; linarith [norm_nonneg y]
    have hker : LinearMap.ker (1 - T).toLinearMap = ⊥ := by
      ext y; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, one_apply_eq_self, Submodule.mem_bot]
      constructor
      · intro hy
        have h : y - (1 / 2 : ℂ) • y = (1 / 2 : ℂ) • y := calc
          y - (1 / 2 : ℂ) • y = (1 : ℂ) • y - (1 / 2 : ℂ) • y := by rw [one_smul]
          _ = ((1 : ℂ) - 1 / 2) • y := (sub_smul _ _ _).symm
          _ = (1 / 2 : ℂ) • y := by norm_num
        have hTy : T y = (1 / 2 : ℂ) • y := rfl
        rw [hTy, h] at hy
        exact (smul_eq_zero.mp hy).resolve_left (by norm_num)
      · rintro rfl; simp
    have hvn := von_neumann_mean_ergodic hT x
    dsimp only at hvn
    have hp0 : (LinearMap.ker (1 - T).toLinearMap).starProjection x = 0 :=
      (Submodule.mem_bot ℂ).mp (hker ▸ Submodule.starProjection_apply_mem _ x)
    rwa [hp0] at hvn
  · have hS : ‖rightShift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hker : LinearMap.ker (1 - rightShift).toLinearMap = ⊥ := by
      ext y; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, one_apply_eq_self, Submodule.mem_bot]
      constructor
      · intro hy
        have hfix : ∀ n : ℕ, y n = (rightShift y) n := fun n ↦
          congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) (sub_eq_zero.mp hy)
        ext n
        induction n with
        | zero => simpa [rightShift, shiftFun] using hfix 0
        | succ k ih => simpa [rightShift, shiftFun, ih] using hfix (k + 1)
      · rintro rfl; simp
    have hvn := von_neumann_mean_ergodic hS x
    dsimp only at hvn
    have hp0 : (LinearMap.ker (1 - rightShift).toLinearMap).starProjection x = 0 :=
      (Submodule.mem_bot ℂ).mp (hker ▸ Submodule.starProjection_apply_mem _ x)
    rwa [hp0] at hvn

end OptimizationDynamics.Test.Foundations.BirkhoffErgodicTheorem
