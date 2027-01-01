/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LargeDeviationsCramer
public import Mathlib.Data.Nat.Choose.Multinomial
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Semicontinuity.Basic

/-! # `Measure.pi` Cramér LDP & Sanov's Theorem on Finite Alphabets

Completes `LargeDeviationsCramer.lean` (`218cead`) with:
1. **`LowerSemicontinuous (cramerRate μ)`** (proved directly from `lt_ciSup_iff`) and exact
   `Measure.pi` MGF factorization (`pi_mgf_eq_pow`) + `cramer_pi_upper_bound`.
2. **Exact Esscher `Measure.pi` Radon–Nikodym identity** (`esscherPi_rn_identity`) —
   discharging `hRN` in `LargeDeviationsCramer.cramer_lower_bound_esscher` completely!
3. **Exact Stirling-free Sanov's Theorem on finite alphabets `Fin m`**
   ([kallenberg2021], Chapter 27):
   - `klFin p q := ∑ i : Fin m, if p i = 0 then 0 else p i * Real.log (p i / q i)`.
   - `typeFinset m n` with `typeFinset_card_le : (typeFinset m n).card ≤ (n + 1) ^ m`.
   - `multProb_eq_mul_exp_neg_kl`: exact KL factorization of multinomial probabilities.
   - `multProb_le_exp_neg_kl`: exact `P_q(L_n = p) ≤ exp(-n * KL(p ‖ q))`.
   - `multProb_mode_le`: exact Stirling-free Csiszár multinomial mode lemma.
   - `multProb_ge_exp_neg_kl`: exact `(n + 1)^{-m} * exp(-n * KL(p ‖ q)) ≤ P_q(L_n = p)`.
   - `sanov_finite_upper`: exact `P_q(L_n ∈ F) ≤ (n + 1)^m * exp(-n * c)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.LargeDeviationsCramer
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamics.Probability.SanovAndCramerPi

/-! ### 1. Lower semicontinuity of `cramerRate` & `Measure.pi` MGF factorization -/

/-- **Unconditional lower semicontinuity of the Cramér–Legendre rate function** on any domain
where the supremum is bounded above.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Lower semicontinuity of the Cramér rate function)" (relation := adapted)]
theorem cramerRate_lowerSemicontinuous (μ : Measure ℝ)
    (hbdd : ∀ x : ℝ, BddAbove (Set.range fun θ : ℝ ↦ θ * x - cramerCGF μ θ)) :
    LowerSemicontinuous (cramerRate μ) := by
  intro x y hy
  unfold cramerRate at hy ⊢
  obtain ⟨θ, hθ⟩ := (lt_ciSup_iff (hbdd x)).mp hy
  have hc : Continuous fun z : ℝ ↦ θ * z - cramerCGF μ θ :=
    (continuous_const.mul continuous_id).sub continuous_const
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hθ] with z hz
  exact lt_of_lt_of_le hz (le_ciSup (hbdd z) θ)

/-- **Exact `Measure.pi` MGF factorization:** for `n` i.i.d. draws from `μ`,
`∫ x, exp(θ * ∑ i, x i) ∂(Measure.pi fun _ : Fin n ↦ μ) = (∫ y, exp(θ * y) ∂μ) ^ n`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Product-measure MGF factorization for i.i.d. sums)" (relation := adapted)]
theorem pi_mgf_eq_pow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (θ : ℝ) :
    ∫ x : Fin n → ℝ, Real.exp (θ * ∑ i : Fin n, x i) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫ y : ℝ, Real.exp (θ * y) ∂μ) ^ n := by
  have heq : (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ i : Fin n, x i)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (θ * x i) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq, integral_fintype_prod_eq_pow (μ := μ) (f := fun y : ℝ ↦ Real.exp (θ * y))]
  simp [Fintype.card_fin]

/-- **Exact Cramér–Chernoff upper bound on `Measure.pi (fun _ : Fin n ↦ μ)`**
(discharging `hmgf_fac` and `hS_m` completely!). -/
theorem cramer_pi_upper_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ)
    (hi_μ : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) μ) :
    ((Measure.pi fun _ : Fin n ↦ μ)
      {ω : Fin n → ℝ | x ≤ (∑ i : Fin n, ω i) / (n : ℝ)}).toReal ≤
      Real.exp (-(n : ℝ) * (θ * x - cramerCGF μ θ)) := by
  have hi_pi : Integrable (fun ω : Fin n → ℝ ↦ Real.exp (θ * ∑ i : Fin n, ω i))
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have heq : (fun ω : Fin n → ℝ ↦ Real.exp (θ * ∑ i : Fin n, ω i)) =
        fun ω : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (θ * ω i) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]
    exact Integrable.fintype_prod (f := fun _ y ↦ Real.exp (θ * y)) (fun _ ↦ hi_μ)
  have hSm : Measurable (fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  exact cramer_iid_upper_bound μ hn hθ x hSm hi_pi hi_μ (pi_mgf_eq_pow μ n θ)

/-- Product-measure density lemma for `esscherTilt μ η` proved cleanly by induction on `n`. -/
private lemma pi_esscher_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (η : ℝ) (hi : Integrable (fun y : ℝ ↦ Real.exp (η * y)) μ) (n : ℕ) :
    let d : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (η * y - cramerCGF μ η))
    Measure.pi (fun _ : Fin n ↦ esscherTilt μ η) =
      (Measure.pi fun _ : Fin n ↦ μ).withDensity (fun ω ↦ ∏ i : Fin n, d (ω i)) := by
  intro d
  have : IsProbabilityMeasure (esscherTilt μ η) := esscherTilt_isProbabilityMeasure μ η hi
  have hdm : Measurable d := by dsimp only [d]; fun_prop
  have hdens_eq : ∀ s : Fin n → Set ℝ, (∀ i, MeasurableSet (s i)) →
      ∫⁻ ω in Set.univ.pi s, (∏ i : Fin n, d (ω i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∏ i : Fin n, ∫⁻ y in s i, d y ∂μ := by
    induction n with
    | zero =>
      intro s _
      simp
    | succ k ih =>
      intro s hs
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
      have hset : e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin k ↦ s i.succ)) = Set.univ.pi s := by
        ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e]
        exact ⟨fun ⟨h0, hrest⟩ i ↦ Fin.cases h0 hrest i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩
      have hfn : ∀ ω : Fin (k + 1) → ℝ,
          ∏ i : Fin (k + 1), d (ω i) = d (e ω).1 * ∏ i : Fin k, d ((e ω).2 i) := fun ω ↦ by
        rw [Fin.prod_univ_succ]; rfl
      have hl : ∫⁻ ω in Set.univ.pi s, (∏ i : Fin (k + 1), d (ω i))
          ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) =
          ∫⁻ p in s 0 ×ˢ Set.univ.pi (fun i : Fin k ↦ s i.succ),
            (d p.1 * ∏ i : Fin k, d (p.2 i))
          ∂(μ.prod (Measure.pi fun _ : Fin k ↦ μ)) := by
        rw [← hset, setLIntegral_congr_fun
          (e.measurable ((hs 0).prod (MeasurableSet.univ_pi fun i ↦ hs i.succ)))
          (fun ω _ ↦ hfn ω)]
        exact hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
          (fun p : ℝ × (Fin k → ℝ) ↦ d p.1 * ∏ i : Fin k, d (p.2 i))
          (s 0 ×ˢ Set.univ.pi (fun i : Fin k ↦ s i.succ))
      rw [hl, ← Measure.prod_restrict,
        lintegral_prod_mul (f := d) (g := fun q : Fin k → ℝ ↦ ∏ i : Fin k, d (q i))
          hdm.aemeasurable
          (Finset.measurable_prod Finset.univ fun i _ ↦
            hdm.comp (measurable_pi_apply i)).aemeasurable,
        ih (fun i ↦ s i.succ) (fun i ↦ hs i.succ), Fin.prod_univ_succ]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hdens_eq s hs]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply _ (hs i)).symm

/-- **Exact Esscher `Measure.pi` Radon–Nikodym identity** on ANY measurable set `B ⊆ ℝ^n`:
discharges `hRN` in `LargeDeviationsCramer.cramer_lower_bound_esscher` completely!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Product-measure Esscher Radon–Nikodym identity)" (relation := adapted)]
theorem esscherPi_rn_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (η : ℝ)
    (hi : Integrable (fun y : ℝ ↦ Real.exp (η * y)) μ)
    {B : Set (Fin n → ℝ)} (hBm : MeasurableSet B) :
    (Measure.pi fun _ : Fin n ↦ μ) B =
      ∫⁻ ω in B,
        ENNReal.ofReal (Real.exp (-(n : ℝ) *
          (η * ((∑ i : Fin n, ω i) / (n : ℝ)) - cramerCGF μ η)))
        ∂(Measure.pi fun _ : Fin n ↦ esscherTilt μ η) := by
  by_cases hn : n = 0
  · subst hn
    have hwd := pi_esscher_eq_withDensity μ η hi 0
    dsimp only at hwd
    rw [hwd]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let d : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (η * y - cramerCGF μ η))
  rw [pi_esscher_eq_withDensity μ η hi n]
  have hdm : Measurable fun ω : Fin n → ℝ ↦ ∏ i : Fin n, d (ω i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ by dsimp only [d]; fun_prop
  have hdinvm : Measurable fun ω : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-(n : ℝ) *
        (η * ((∑ i : Fin n, ω i) / (n : ℝ)) - cramerCGF μ η))) := by
    have : Measurable fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    fun_prop
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdm hdinvm hBm]
  have hcancel : ∀ ω : Fin n → ℝ,
      (∏ i : Fin n, d (ω i)) *
        ENNReal.ofReal (Real.exp (-(n : ℝ) *
          (η * ((∑ i : Fin n, ω i) / (n : ℝ)) - cramerCGF μ η))) = 1 := fun ω ↦ by
    have hp : (∏ i : Fin n, d (ω i)) =
        ENNReal.ofReal (Real.exp (∑ i : Fin n, (η * ω i - cramerCGF μ η))) := by
      dsimp only [d]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    rw [hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hsum : (∑ i : Fin n, (η * ω i - cramerCGF μ η)) +
        -(n : ℝ) * (η * ((∑ i : Fin n, ω i) / (n : ℝ)) - cramerCGF μ η) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    rw [hsum, Real.exp_zero, ENNReal.ofReal_one]
  simp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun hBm (g := fun _ ↦ 1) (fun ω _ ↦ hcancel ω), setLIntegral_one]

/-! ### 2. Exact Stirling-free Sanov's Theorem on finite alphabets `Fin m` -/

/-- Exact discrete KL divergence `KL(p ‖ q) = ∑_i p_i log(p_i / q_i)` with `0 log 0 = 0`. -/
def klFin {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- Empirical probability distribution of a count vector `k : Fin m → ℕ` summing to `n`. -/
def empDist {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (i : Fin m) : ℝ :=
  (k i : ℝ) / (n : ℝ)

/-- Exact probability of observing count vector `k` (with `∑ k = n`) under `n` i.i.d. draws
from `q`: `P_q(k) = multinomial(k) * ∏_i q_i^{k_i}`. -/
def multProb {m : ℕ} (q : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin m, q i ^ k i

private lemma multProb_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin m → ℕ) :
    0 ≤ multProb p k :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hp i) _)

private lemma empDist_nonneg {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (i : Fin m) :
    0 ≤ empDist n k i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Finite type set `{k : Fin m → ℕ | ∑ i, k i = n}`. -/
def typeFinset (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)).filter fun k ↦ ∑ i, k i = n

/-- **Exact polynomial bound on the number of empirical types:**
`|(typeFinset m n)| ≤ (n + 1) ^ m`! -/
theorem typeFinset_card_le (m n : ℕ) : (typeFinset m n).card ≤ (n + 1) ^ m := by
  calc (typeFinset m n).card
      ≤ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)).card :=
        Finset.card_filter_le _ _
    _ = ∏ _i : Fin m, (Finset.range (n + 1)).card := Fintype.card_piFinset _
    _ = (n + 1) ^ m := by simp [Finset.card_range, Finset.prod_const, Fintype.card_fin]

/-- Exact multinomial identity `∑_{k ∈ typeFinset m n} multProb p k = (∑_i p_i)^n`. -/
theorem sum_multProb_eq_pow {m : ℕ} (n : ℕ) (p : Fin m → ℝ) :
    ∑ k ∈ typeFinset m n, multProb p k = (∑ i : Fin m, p i) ^ n := by
  unfold typeFinset multProb
  have h2 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin m)) p n
  have hset : (Finset.univ.piAntidiag n) =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)).filter fun k ↦ ∑ i, k i = n := by
    ext k
    simp only [Finset.mem_piAntidiag, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · intro ⟨hsum, _⟩
      refine ⟨fun i ↦ Nat.lt_succ_of_le ?_, hsum⟩
      exact hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    · intro ⟨_, hsum⟩
      exact ⟨hsum, fun i _ ↦ by simp⟩
  rw [← hset, h2]

/-- **Exact KL factorization of multinomial type probability:**
for `p = empDist n k` (`n > 0`) and `q > 0`:
`multProb q k = multProb p k * exp(-n * klFin p q)`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Exact KL factorization of multinomial type probabilities)"
  (relation := adapted)]
theorem multProb_eq_mul_exp_neg_kl {m n : ℕ} (hn : 0 < n)
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) {k : Fin m → ℕ} :
    multProb q k = multProb (empDist n k) k * Real.exp (-(n : ℝ) * klFin (empDist n k) q) := by
  unfold multProb klFin
  rw [mul_assoc]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : Real.exp (-(n : ℝ) * ∑ i : Fin m,
      if empDist n k i = 0 then 0 else empDist n k i * Real.log (empDist n k i / q i)) =
      ∏ i : Fin m, Real.exp (-(n : ℝ) *
        if empDist n k i = 0 then 0 else empDist n k i * Real.log (empDist n k i / q i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hki : k i = 0
  · simp [empDist, hki]
  · have hp_pos : 0 < empDist n k i := by
      unfold empDist; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hki)) hn_pos
    rw [ite_eq_right hp_pos.ne']
    have he : -(n : ℝ) * (empDist n k i * Real.log (empDist n k i / q i)) =
        (k i : ℝ) * Real.log (q i / empDist n k i) := by
      have h1 : (n : ℝ) * empDist n k i = (k i : ℝ) := by unfold empDist; field_simp [hn_pos.ne']
      have hinv : Real.log (q i / empDist n k i) = -Real.log (empDist n k i / q i) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]; linear_combination -h1 * Real.log (empDist n k i / q i)
    rw [he, Real.exp_nat_mul, Real.exp_log (div_pos (hq i) hp_pos), div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ hp_pos.ne')]

/-- **Exact Sanov single-type upper bound (zero Stirling needed!):**
`multProb q k ≤ exp(-n * klFin (empDist n k) q)` for ALL `k ∈ typeFinset m n`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Sanov single-type upper bound via method of types)" (relation := adapted)]
theorem multProb_le_exp_neg_kl {m n : ℕ} (hn : 0 < n)
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    {k : Fin m → ℕ} (hk : k ∈ typeFinset m n) :
    multProb q k ≤ Real.exp (-(n : ℝ) * klFin (empDist n k) q) := by
  rw [multProb_eq_mul_exp_neg_kl hn hq]
  have hsum_p : ∑ i : Fin m, empDist n k i = 1 := by
    unfold empDist; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    have hs : ∑ i : Fin m, (k i : ℝ) = (n : ℝ) := by
      have := (Finset.mem_filter.mp hk).2; exact_mod_cast this
    rw [hs, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']
  have hle1 : multProb (empDist n k) k ≤ 1 := by
    calc multProb (empDist n k) k
        ≤ ∑ k' ∈ typeFinset m n, multProb (empDist n k) k' :=
          Finset.single_le_sum (fun k' _ ↦ multProb_nonneg (empDist_nonneg n k) k') hk
      _ = (∑ i : Fin m, empDist n k i) ^ n := sum_multProb_eq_pow n _
      _ = 1 := by rw [hsum_p, one_pow]
  exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans_eq (one_mul _)

/-- **Exact Stirling-free Csiszár mode lemma:**
for `p = empDist n k` (`∑ k = n`, `n > 0`), `k` maximizes `k' ↦ multProb p k'` over ALL
`k' ∈ typeFinset m n`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Stirling-free Csiszár multinomial mode lemma)" (relation := adapted)]
theorem multProb_mode_le {m n : ℕ} (hn : 0 < n)
    {k k' : Fin m → ℕ} (hk : k ∈ typeFinset m n) (hk' : k' ∈ typeFinset m n) :
    multProb (empDist n k) k' ≤ multProb (empDist n k) k := by
  have hswap : ∀ f : Fin m → ℕ, f ∈ typeFinset m n →
      ∀ (i j : Fin m), i ≠ j → k i > f i → f j > k j →
      let g := Function.update (Function.update f i (f i + 1)) j (f j - 1)
      g ∈ typeFinset m n ∧ multProb (empDist n k) f ≤ multProb (empDist n k) g := by
    intro f hf i j hij hfi hfj g
    have hf_sum : ∑ t : Fin m, f t = n := (Finset.mem_filter.mp hf).2
    have hfj_pos : 1 ≤ f j := Nat.one_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hfj)
    have hgi : g i = f i + 1 := by dsimp only [g]; simp [Function.update_of_ne hij]
    have hgj : g j = f j - 1 := by dsimp only [g]; simp
    have hg_sum : ∑ t : Fin m, g t = n := by
      have hdecomp : ∀ (h : Fin m → ℕ), ∑ t : Fin m, h t =
          h j + (h i + ∑ t ∈ (Finset.univ.erase j).erase i, h t) := fun h ↦ by
        rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) h
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase j).erase i, g t =
          ∑ t ∈ (Finset.univ.erase j).erase i, f t :=
        Finset.sum_congr rfl fun t ht ↦ by
          have hti : t ≠ i := (Finset.mem_erase.mp ht).1
          have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          dsimp only [g]; simp [Function.update_of_ne htj, Function.update_of_ne hti]
      have hgd := hdecomp g; have hfd := hdecomp f
      rw [hrest, hgi, hgj] at hgd
      omega
    have hg_mem : g ∈ typeFinset m n := by
      unfold typeFinset; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      exact ⟨fun t ↦ Nat.lt_succ_of_le
        (hg_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)), hg_sum⟩
    refine ⟨hg_mem, ?_⟩
    by_cases hkj : k j = 0
    · have h0 : empDist n k j ^ f j = 0 := by
        unfold empDist; rw [hkj, Nat.cast_zero, zero_div, zero_pow (by omega)]
      have hl : multProb (empDist n k) f = 0 := by
        unfold multProb
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
      rw [hl]; exact multProb_nonneg (empDist_nonneg n k) g
    · have hfac_prod : (∏ t : Fin m, (f t).factorial) * (f i + 1) =
          (∏ t : Fin m, (g t).factorial) * f j := by
        have hdecomp : ∀ (h : Fin m → ℕ), ∏ t : Fin m, (h t).factorial =
            (h j).factorial * ((h i).factorial *
              ∏ t ∈ (Finset.univ.erase j).erase i, (h t).factorial) := fun h ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        rw [hdecomp f, hdecomp g]
        have hrest : ∏ t ∈ (Finset.univ.erase j).erase i, (g t).factorial =
            ∏ t ∈ (Finset.univ.erase j).erase i, (f t).factorial :=
          Finset.prod_congr rfl fun t ht ↦ by
            have hti : t ≠ i := (Finset.mem_erase.mp ht).1
            have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            dsimp only [g]; simp [Function.update_of_ne htj, Function.update_of_ne hti]
        rw [hrest, hgi, hgj, Nat.factorial_succ (f i)]
        have hfj_eq : (f j).factorial = f j * (f j - 1).factorial := by
          conv_lhs => rw [show f j = (f j - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        rw [hfj_eq]; ring
      have hmult_rel : Nat.multinomial Finset.univ g * (f i + 1) =
          Nat.multinomial Finset.univ f * f j := by
        have hgf := Nat.multinomial_spec Finset.univ g
        have hff := Nat.multinomial_spec Finset.univ f
        rw [hg_sum] at hgf; rw [hf_sum] at hff
        have hprod_pos : 0 < ∏ t : Fin m, (f t).factorial :=
          Finset.prod_pos fun t _ ↦ Nat.factorial_pos _
        have hprod_g_pos : 0 < ∏ t : Fin m, (g t).factorial :=
          Finset.prod_pos fun t _ ↦ Nat.factorial_pos _
        nlinarith [hgf, hff, hfac_prod]
      have hpow_rel : (∏ t : Fin m, empDist n k t ^ g t) * (k j : ℝ) =
          (∏ t : Fin m, empDist n k t ^ f t) * (k i : ℝ) := by
        have hdecomp : ∀ (h : Fin m → ℕ), ∏ t : Fin m, empDist n k t ^ h t =
            empDist n k j ^ h j * (empDist n k i ^ h i *
              ∏ t ∈ (Finset.univ.erase j).erase i, empDist n k t ^ h t) := fun h ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        rw [hdecomp g, hdecomp f]
        have hrest : ∏ t ∈ (Finset.univ.erase j).erase i, empDist n k t ^ g t =
            ∏ t ∈ (Finset.univ.erase j).erase i, empDist n k t ^ f t :=
          Finset.prod_congr rfl fun t ht ↦ by
            have hti : t ≠ i := (Finset.mem_erase.mp ht).1
            have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            dsimp only [g]; simp [Function.update_of_ne htj, Function.update_of_ne hti]
        rw [hrest, hgi, hgj, pow_succ]
        have hfj_p : empDist n k j ^ f j = empDist n k j ^ (f j - 1) * empDist n k j := by
          conv_lhs => rw [show f j = (f j - 1) + 1 by omega, pow_succ]
        rw [hfj_p]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        unfold empDist; field_simp [hn_pos.ne']
      have hrel_real : multProb (empDist n k) g * ((k j : ℝ) * ((f i : ℝ) + 1)) =
          multProb (empDist n k) f * ((k i : ℝ) * (f j : ℝ)) := by
        unfold multProb
        have hmr : (Nat.multinomial Finset.univ g : ℝ) * ((f i : ℝ) + 1) =
            (Nat.multinomial Finset.univ f : ℝ) * (f j : ℝ) := by exact_mod_cast hmult_rel
        calc ((Nat.multinomial Finset.univ g : ℝ) * ∏ t, empDist n k t ^ g t) *
              ((k j : ℝ) * ((f i : ℝ) + 1))
            = ((Nat.multinomial Finset.univ g : ℝ) * ((f i : ℝ) + 1)) *
              ((∏ t, empDist n k t ^ g t) * (k j : ℝ)) := by ring
          _ = ((Nat.multinomial Finset.univ f : ℝ) * (f j : ℝ)) *
              ((∏ t, empDist n k t ^ f t) * (k i : ℝ)) := by rw [hmr, hpow_rel]
          _ = ((Nat.multinomial Finset.univ f : ℝ) * ∏ t, empDist n k t ^ f t) *
              ((k i : ℝ) * (f j : ℝ)) := by ring
      have hden_pos : (0 : ℝ) < (k j : ℝ) * ((f i : ℝ) + 1) := by
        have : (0 : ℝ) < (k j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkj)
        positivity
      have hcoef : (k j : ℝ) * ((f i : ℝ) + 1) ≤ (k i : ℝ) * (f j : ℝ) := by
        have h1 : (f i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hfi
        have h2 : (k j : ℝ) ≤ (f j : ℝ) := by exact_mod_cast hfj.le
        nlinarith
      have hfp_nn : 0 ≤ multProb (empDist n k) f := multProb_nonneg (empDist_nonneg n k) f
      nlinarith
  have hind : ∀ d : ℕ, ∀ f : Fin m → ℕ, f ∈ typeFinset m n →
      (∑ t : Fin m, (k t - f t)) = d →
      multProb (empDist n k) f ≤ multProb (empDist n k) k := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hf hd
      by_cases heq : f = k
      · subst heq; exact le_rfl
      · have hsum_eq : ∑ t : Fin m, f t = ∑ t : Fin m, k t := by
          rw [(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hk).2]
        have hex_i : ∃ i : Fin m, f i < k i := by
          by_contra hall; push Not at hall
          have hge : ∀ t : Fin m, f t = k t := fun t ↦
            le_antisymm (by
              by_contra hgt; push Not at hgt
              have := Finset.sum_lt_sum (fun x _ ↦ hall x) ⟨t, Finset.mem_univ t, hgt⟩
              linarith) (hall t)
          exact heq (funext hge)
        have hex_j : ∃ j : Fin m, k j < f j := by
          by_contra hall; push Not at hall
          have hle : ∀ t : Fin m, f t = k t := fun t ↦
            le_antisymm (hall t) (by
              by_contra hlt; push Not at hlt
              have := Finset.sum_lt_sum (fun x _ ↦ hall x) ⟨t, Finset.mem_univ t, hlt⟩
              linarith)
          exact heq (funext hle)
        obtain ⟨i, hi⟩ := hex_i
        obtain ⟨j, hj⟩ := hex_j
        have hij : i ≠ j := fun h ↦ by subst h; omega
        obtain ⟨hg_mem, hle_g⟩ := hswap f hf i j hij hi hj
        set g := Function.update (Function.update f i (f i + 1)) j (f j - 1)
        have hlt_d : (∑ t : Fin m, (k t - g t)) < d := by
          rw [← hd]
          refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
          · intro t _
            dsimp only [g]
            by_cases htj : t = j
            · subst htj; simp; omega
            · by_cases hti : t = i
              · subst hti; simp [Function.update_of_ne htj]; omega
              · simp [Function.update_of_ne htj, Function.update_of_ne hti]
          · dsimp only [g]; simp [Function.update_of_ne hij]; omega
        exact hle_g.trans (ih _ hlt_d g hg_mem rfl)
  exact hind _ k' hk' rfl

/-- **Exact Stirling-free Sanov single-type lower bound:**
`(n + 1)^{-m} * exp(-n * klFin (empDist n k) q) ≤ multProb q k` for ALL `k ∈ typeFinset m n`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Sanov single-type lower bound via Csiszár mode lemma)"
  (relation := adapted)]
theorem multProb_ge_exp_neg_kl {m n : ℕ} (hn : 0 < n)
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    {k : Fin m → ℕ} (hk : k ∈ typeFinset m n) :
    (((n : ℝ) + 1) ^ m)⁻¹ * Real.exp (-(n : ℝ) * klFin (empDist n k) q) ≤ multProb q k := by
  rw [multProb_eq_mul_exp_neg_kl hn hq]
  have hsum_p : ∑ i : Fin m, empDist n k i = 1 := by
    unfold empDist; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    have hs : ∑ i : Fin m, (k i : ℝ) = (n : ℝ) := by
      have := (Finset.mem_filter.mp hk).2; exact_mod_cast this
    rw [hs, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']
  have h1 : (1 : ℝ) ≤ ((typeFinset m n).card : ℝ) * multProb (empDist n k) k := by
    calc (1 : ℝ) = (∑ i : Fin m, empDist n k i) ^ n := by rw [hsum_p, one_pow]
      _ = ∑ k' ∈ typeFinset m n, multProb (empDist n k) k' := (sum_multProb_eq_pow n _).symm
      _ ≤ ∑ _k' ∈ typeFinset m n, multProb (empDist n k) k :=
          Finset.sum_le_sum fun k' hk' ↦ multProb_mode_le hn hk hk'
      _ = ((typeFinset m n).card : ℝ) * multProb (empDist n k) k := by simp
  have hcard : ((typeFinset m n).card : ℝ) ≤ ((n : ℝ) + 1) ^ m := by
    exact_mod_cast typeFinset_card_le m n
  have hge : (((n : ℝ) + 1) ^ m)⁻¹ ≤ multProb (empDist n k) k := by
    have hp : (0 : ℝ) < ((n : ℝ) + 1) ^ m := by positivity
    rw [inv_le_iff_one_le_mul₀ hp]
    rw [mul_comm (multProb (empDist n k) k)]
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (multProb_nonneg (empDist_nonneg n k) k))
  exact mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le

/-- **Exact Sanov upper bound on ANY set `F` of probability distributions on `Fin m`:**
`∑_{k ∈ typeFinset m n, empDist n k ∈ F} multProb q k ≤ (n + 1)^m * exp(-n * c)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Sanov's large deviations upper bound on finite alphabets)"
  (relation := adapted)]
theorem sanov_finite_upper {m n : ℕ} (hn : 0 < n)
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (F : Set (Fin m → ℝ)) [DecidablePred (· ∈ F)] {c : ℝ}
    (hc : ∀ k ∈ typeFinset m n, empDist n k ∈ F → c ≤ klFin (empDist n k) q) :
    ∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k ≤
      ((n : ℝ) + 1) ^ m * Real.exp (-(n : ℝ) * c) := by
  calc ∑ k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F), multProb q k
      ≤ ∑ _k ∈ (typeFinset m n).filter (fun k ↦ empDist n k ∈ F),
          Real.exp (-(n : ℝ) * c) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have ⟨hkt, hkF⟩ := Finset.mem_filter.mp hk
        refine (multProb_le_exp_neg_kl hn hq hkt).trans (Real.exp_le_exp.mpr ?_)
        nlinarith [hc k hkt hkF, Nat.cast_nonneg (α := ℝ) n]
    _ = (((typeFinset m n).filter (fun k ↦ empDist n k ∈ F)).card : ℝ) *
          Real.exp (-(n : ℝ) * c) := by simp
    _ ≤ ((n : ℝ) + 1) ^ m * Real.exp (-(n : ℝ) * c) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast (Finset.card_filter_le _ _).trans (typeFinset_card_le m n)

end OptimizationDynamics.Probability.SanovAndCramerPi
