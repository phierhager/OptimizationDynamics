/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Measurability.Init

/-!
# Borwein–Preiss Smooth Variational Principle and Fuzzy Fréchet Sum Rules (`2.13`)

Constructs the quadratic Borwein–Preiss smooth variational principle on arbitrary real Hilbert
spaces `[InnerProductSpace ℝ H] [CompleteSpace H]` and derives the fuzzy Fréchet subdifferential
sum rules:

* **`borwein_preiss_smooth_variational`** (`[borwein1987]`): every lower semicontinuous,
  bounded-below extended-real function `φ : H → EReal` attaining within `ε` of its infimum at
  `x₀` admits a point `v` within `δ` of `x₀` and a smooth quadratic perturbation `Δ` with
  `φ v ≤ φ x₀`, `‖Δ'‖ ≤ 11 * ε / δ`, and global minimum of `φ + Δ` at `v`.
* **`frechetSubdiff_fuzzy_sum_hilbert`** (`[mordukhovich2006]`): infinite-dimensional fuzzy
  Fréchet sum rule on arbitrary real Hilbert spaces when one summand is locally Lipschitz.
* **`frechetSubdiff_fuzzy_sum_finiteDimensional`**: see companion module `FuzzyFrechetSum.lean`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.VariationalAnalysis

section BorweinPreiss

private lemma ereal_coe_iInf_eq {α : Type*} {f : α → EReal} {m : ℝ}
    (hm : ∀ a, (m : EReal) ≤ f a) {a₀ : α} (ha₀ : f a₀ ≠ ⊤) :
    ((⨅ a, f a).toReal : EReal) = ⨅ a, f a := by
  refine EReal.coe_toReal ?_ ?_
  · exact ne_top_of_le_ne_top ha₀ (iInf_le f a₀)
  · exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (le_iInf hm))

private lemma hasSum_half_pow : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h0 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [h1] at h0
  have h2 := h0.mul_left (1 / 2 : ℝ)
  simpa [pow_succ', mul_comm, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h2

private lemma hasSum_quarter_pow : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3 : ℝ) := by
  have h0 := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by positivity) (by norm_num)
  convert h0 using 1
  norm_num

/-- **Borwein–Preiss Smooth Variational Principle** `[borwein1987]` on arbitrary real Hilbert
spaces: if `φ : H → EReal` is lower semicontinuous, bounded below, finite at `x₀`, and within
`ε` of its global infimum at `x₀`, then for any `δ > 0` there exist `v` with `‖v - x₀‖ ≤ δ`,
`φ v ≤ φ x₀`, and a smooth nonnegative perturbation `Δ : H → ℝ` globally minimizing `φ + Δ`
at `v` with Fréchet derivative norm `‖Δ'‖ ≤ 11 * ε / δ`. -/
@[main_result, cite borwein1987 "Theorem 2.6, Borwein–Preiss smooth variational principle"]
theorem borwein_preiss_smooth_variational {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} {x₀ : H} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ y, φ y ≠ ⊥)
    (hfin : φ x₀ ≠ ⊤)
    (hinf : ∃ m : ℝ, ∀ y, (m : EReal) ≤ φ y)
    (happrox : ∀ y, ((φ x₀).toReal - ε : EReal) ≤ φ y) :
    ∃ v : H, ∃ Δ : H → ℝ, ∃ Δ' : StrongDual ℝ H,
      ‖v - x₀‖ ≤ δ ∧
      φ v ≠ ⊥ ∧ φ v ≠ ⊤ ∧
      φ v ≤ φ x₀ ∧
      HasFDerivAt Δ Δ' v ∧
      ‖Δ'‖ ≤ 11 * ε / δ ∧
      (∀ y, (0 : ℝ) ≤ Δ y) ∧
      (∀ y, φ v + (Δ v : EReal) ≤ φ y + (Δ y : EReal)) := by
  obtain ⟨m, hm⟩ := hinf
  let lam : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let del : ℕ → ℝ := fun n ↦ ε * (1 / 8 : ℝ) ^ n
  let w : ℝ := 8 * ε / (δ ^ 2)
  have hw_pos : 0 < w := by positivity
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hdel_pos : ∀ n, 0 < del n := fun n ↦ by dsimp [del]; positivity
  let Inv (n : ℕ) (p : H × (H → ℝ)) : Prop :=
    (∀ y, 0 ≤ p.2 y) ∧
    (φ p.1 ≠ ⊤) ∧
    (φ p.1 + (p.2 p.1 : EReal) ≤ φ x₀) ∧
    ((φ p.1 + (p.2 p.1 : EReal)).toReal ≤
      (⨅ y : H, φ y + (p.2 y : EReal)).toReal + del n)
  have hInv0 : Inv 0 (x₀, fun _ ↦ 0) := by
    refine ⟨fun _ ↦ le_rfl, hfin, by simp, ?_⟩
    have hle_inf : ((φ x₀).toReal - ε : EReal) ≤ ⨅ y : H, φ y := le_iInf happrox
    have hcoe_inf := ereal_coe_iInf_eq hm hfin
    rw [← hcoe_inf, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_inf
    dsimp only
    simp only [EReal.coe_zero, add_zero, del, pow_zero, mul_one]
    linarith
  have hstep : ∀ (n : ℕ) (p : {p : H × (H → ℝ) // Inv n p}),
      {q : H × (H → ℝ) // Inv (n + 1) q ∧
        (∀ y, q.2 y = p.1.2 y + w * lam n * ‖y - p.1.1‖ ^ 2) ∧
        (φ q.1 + (q.2 q.1 : EReal) ≤ φ p.1.1 + (p.1.2 p.1.1 : EReal))} := by
    intro n ⟨⟨v_n, S_n⟩, ⟨hS_nn, hv_top, hv_x₀, hv_gap⟩⟩
    let S' : H → ℝ := fun y ↦ S_n y + w * lam n * ‖y - v_n‖ ^ 2
    have hS'_nn : ∀ y, 0 ≤ S' y := fun y ↦
      add_nonneg (hS_nn y) (mul_nonneg (mul_nonneg hw_pos.le (hlam_pos n).le) (sq_nonneg _))
    have hS'_hm : ∀ y, (m : EReal) ≤ φ y + (S' y : EReal) := fun y ↦ by
      have h1 : (m : EReal) + ((0 : ℝ) : EReal) ≤ φ y + (S' y : EReal) :=
        add_le_add (hm y) (EReal.coe_le_coe_iff.mpr (hS'_nn y))
      simpa using h1
    have hS'_vn : S' v_n = S_n v_n := by simp [S']
    have hv_n_fin' : φ v_n + (S' v_n : EReal) ≠ ⊤ := by
      rw [hS'_vn]
      exact EReal.add_ne_top hv_top (EReal.coe_ne_top _)
    have hcoe_I' := ereal_coe_iInf_eq hS'_hm hv_n_fin'
    let I' : ℝ := (⨅ y : H, φ y + (S' y : EReal)).toReal
    have hv_n_le_I' : (I' : EReal) ≤ φ v_n + (S_n v_n : EReal) := by
      dsimp only [I']
      rw [hcoe_I', ← hS'_vn]
      exact iInf_le _ v_n
    have hex : ∃ v_next : H, Inv (n + 1) (v_next, S') ∧
        φ v_next + (S' v_next : EReal) ≤ φ v_n + (S_n v_n : EReal) := by
      by_cases hle : (φ v_n + (S_n v_n : EReal)).toReal ≤ I'
      · refine ⟨v_n, ⟨hS'_nn, hv_top, ?_, ?_⟩, by simp [S']⟩
        · simpa [S'] using hv_x₀
        · dsimp only
          rw [hS'_vn]
          linarith [hdel_pos (n + 1)]
      · have hlt : I' < (φ v_n + (S_n v_n : EReal)).toReal := lt_of_not_ge hle
        let gap : ℝ := min (del (n + 1)) ((φ v_n + (S_n v_n : EReal)).toReal - I')
        have hgap_pos : 0 < gap := lt_min (hdel_pos (n + 1)) (sub_pos.mpr hlt)
        have hinf_lt : ⨅ y : H, φ y + (S' y : EReal) < ((I' + gap : ℝ) : EReal) := by
          rw [← hcoe_I', EReal.coe_lt_coe_iff]
          linarith
        obtain ⟨y, hy⟩ := iInf_lt_iff.mp hinf_lt
        have hy_top : φ y ≠ ⊤ := by
          intro htop
          have : φ y + (S' y : EReal) = ⊤ := by simp [htop]
          rw [this] at hy
          exact not_top_lt hy
        have hy_bot : φ y + (S' y : EReal) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (hS'_hm y))
        have hy_fin : φ y + (S' y : EReal) ≠ ⊤ := ne_top_of_lt hy
        have hgap_vn : (I' + gap : ℝ) ≤ (φ v_n + (S_n v_n : EReal)).toReal := by
          have := min_le_right (del (n + 1)) ((φ v_n + (S_n v_n : EReal)).toReal - I')
          dsimp [gap]
          linarith
        have hvn_bot : φ v_n + (S_n v_n : EReal) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (by
            simpa using add_le_add (hm v_n) (EReal.coe_le_coe_iff.mpr (hS_nn v_n))))
        have hvn_top : φ v_n + (S_n v_n : EReal) ≠ ⊤ := EReal.add_ne_top hv_top (EReal.coe_ne_top _)
        have hy_le_vn : φ y + (S' y : EReal) ≤ φ v_n + (S_n v_n : EReal) := by
          calc φ y + (S' y : EReal) ≤ ((I' + gap : ℝ) : EReal) := hy.le
            _ ≤ ((φ v_n + (S_n v_n : EReal)).toReal : EReal) := EReal.coe_le_coe_iff.mpr hgap_vn
            _ = φ v_n + (S_n v_n : EReal) := EReal.coe_toReal hvn_top hvn_bot
        have hy_toReal : (φ y + (S' y : EReal)).toReal ≤ I' + del (n + 1) := by
          have h1 : (φ y + (S' y : EReal)).toReal ≤ I' + gap := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_fin hy_bot]
            exact hy.le
          exact h1.trans (add_le_add_right (min_le_left _ _) I')
        exact ⟨y, ⟨hS'_nn, hy_top, hy_le_vn.trans hv_x₀, hy_toReal⟩, hy_le_vn⟩
    classical
    exact ⟨(hex.choose, S'), hex.choose_spec.1, fun _ ↦ rfl, hex.choose_spec.2⟩
  let seq : (n : ℕ) → {p : H × (H → ℝ) // Inv n p} :=
    Nat.rec ⟨(x₀, fun _ ↦ 0), hInv0⟩ (fun n st ↦ ⟨(hstep n st).1, (hstep n st).2.1⟩)
  let v_seq : ℕ → H := fun n ↦ (seq n).1.1
  let S_seq : ℕ → (H → ℝ) := fun n ↦ (seq n).1.2
  have hS_rec : ∀ n y, S_seq (n + 1) y = S_seq n y + w * lam n * ‖y - v_seq n‖ ^ 2 :=
    fun n y ↦ (hstep n (seq n)).2.2.1 y
  have hφ_dec : ∀ n, φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal) ≤
      φ (v_seq n) + (S_seq n (v_seq n) : EReal) :=
    fun n ↦ (hstep n (seq n)).2.2.2
  have hv_step_sq : ∀ n, w * lam n * ‖v_seq (n + 1) - v_seq n‖ ^ 2 ≤ del n := by
    intro n
    have hInv_n := (seq n).2
    have hS_hm_n : ∀ y, (m : EReal) ≤ φ y + (S_seq n y : EReal) := fun y ↦ by
      have h1 : (m : EReal) + ((0 : ℝ) : EReal) ≤ φ y + (S_seq n y : EReal) :=
        add_le_add (hm y) (EReal.coe_le_coe_iff.mpr (hInv_n.1 y))
      simpa using h1
    have hfin_n : φ (v_seq n) + (S_seq n (v_seq n) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hInv_n.2.1 (EReal.coe_ne_top _)
    have hcoe_I_n := ereal_coe_iInf_eq hS_hm_n hfin_n
    let I_n : ℝ := (⨅ y : H, φ y + (S_seq n y : EReal)).toReal
    have hInv_next := (seq (n + 1)).2
    have hfin_next : φ (v_seq (n + 1)) + (S_seq n (v_seq (n + 1)) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hInv_next.2.1 (EReal.coe_ne_top _)
    have hbot_next : φ (v_seq (n + 1)) + (S_seq n (v_seq (n + 1)) : EReal) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (hS_hm_n (v_seq (n + 1))))
    have hI_le_next : I_n ≤ (φ (v_seq (n + 1)) + (S_seq n (v_seq (n + 1)) : EReal)).toReal := by
      rw [← EReal.coe_le_coe_iff, hcoe_I_n, EReal.coe_toReal hfin_next hbot_next]
      exact iInf_le _ (v_seq (n + 1))
    have hnext_bot' : φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (by
        have h1 : (m : EReal) + ((0 : ℝ) : EReal) ≤
            φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal) :=
          add_le_add (hm _) (EReal.coe_le_coe_iff.mpr (hInv_next.1 _))
        simpa using h1))
    have hnext_top' : φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hInv_next.2.1 (EReal.coe_ne_top _)
    have hbot_n : φ (v_seq n) + (S_seq n (v_seq n) : EReal) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (hS_hm_n (v_seq n)))
    have hdec_real : (φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal)).toReal ≤
        (φ (v_seq n) + (S_seq n (v_seq n) : EReal)).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hnext_top' hnext_bot',
        EReal.coe_toReal hfin_n hbot_n]
      exact hφ_dec n
    have hsplit : (φ (v_seq (n + 1)) + (S_seq (n + 1) (v_seq (n + 1)) : EReal)).toReal =
        (φ (v_seq (n + 1)) + (S_seq n (v_seq (n + 1)) : EReal)).toReal +
          w * lam n * ‖v_seq (n + 1) - v_seq n‖ ^ 2 := by
      rw [hS_rec n (v_seq (n + 1)), EReal.coe_add, ← add_assoc]
      have hfin_φ : φ (v_seq (n + 1)) ≠ ⊤ := hInv_next.2.1
      have hbot_φ : φ (v_seq (n + 1)) ≠ ⊥ := hbot (v_seq (n + 1))
      rw [← EReal.coe_toReal hfin_φ hbot_φ, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
      rfl
    have hgap_n := hInv_n.2.2.2
    change (φ (v_seq n) + (S_seq n (v_seq n) : EReal)).toReal ≤ I_n + del n at hgap_n
    linarith
  have hv_step : ∀ n, ‖v_seq (n + 1) - v_seq n‖ ≤ (δ / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hsq := hv_step_sq n
    have hpow_eq : w * lam n * ‖v_seq (n + 1) - v_seq n‖ ^ 2 =
        4 * ε / (δ ^ 2) * ((1 / 2 : ℝ) ^ n) * ‖v_seq (n + 1) - v_seq n‖ ^ 2 := by
      dsimp [w, lam]
      rw [pow_succ']
      ring
    have hdel_eq : del n = ε * ((1 / 2 : ℝ) ^ n) ^ 3 := by
      dsimp [del]
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]
    rw [hpow_eq, hdel_eq] at hsq
    have hle : ‖v_seq (n + 1) - v_seq n‖ ^ 2 ≤ ((δ / 2) * (1 / 2 : ℝ) ^ n) ^ 2 := by
      have hdiv : 0 < 4 * ε / (δ ^ 2) * ((1 / 2 : ℝ) ^ n) := by positivity
      have h1 : ‖v_seq (n + 1) - v_seq n‖ ^ 2 ≤
          (ε * ((1 / 2 : ℝ) ^ n) ^ 3) / (4 * ε / (δ ^ 2) * ((1 / 2 : ℝ) ^ n)) :=
        (le_div_iff₀' hdiv).mpr hsq
      refine h1.trans_eq ?_
      have hpne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hε.ne', hδ.ne', hpne]
      ring
    have h_res := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h_res
    exact h_res
  have hcauchy : CauchySeq v_seq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (δ / 2) (by norm_num) (fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]; exact hv_step n)
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_tail : ∀ n, ‖v - v_seq n‖ ≤ δ * (1 / 2 : ℝ) ^ n := by
    intro n
    have hbd : ∀ k, dist (v_seq (n + k)) (v_seq n) ≤
        (δ / 2) * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) / (1 - 1 / 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc dist (v_seq (n + (k + 1))) (v_seq n)
            ≤ dist (v_seq (n + (k + 1))) (v_seq (n + k)) + dist (v_seq (n + k)) (v_seq n) :=
              dist_triangle _ _ _
          _ ≤ (δ / 2) * (1 / 2 : ℝ) ^ (n + k) +
                (δ / 2) * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) / (1 - 1 / 2) := by
              refine add_le_add ?_ ih
              simpa [dist_eq_norm, add_assoc] using hv_step (n + k)
          _ = (δ / 2) * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1)) / (1 - 1 / 2) := by
              rw [pow_add, pow_succ']
              ring
    have hbd_simple : ∀ k, dist (v_seq (n + k)) (v_seq n) ≤ δ * (1 / 2 : ℝ) ^ n := by
      intro k
      refine (hbd k).trans ?_
      have hpos1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
        sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
      have hle1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := sub_le_self 1 (by positivity)
      calc (δ / 2) * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) / (1 - 1 / 2)
          ≤ (δ / 2) * (1 / 2 : ℝ) ^ n * 1 / (1 - 1 / 2) := by gcongr
        _ = δ * (1 / 2 : ℝ) ^ n := by ring
    have hlim_n :
        Tendsto (fun k ↦ dist (v_seq (n + k)) (v_seq n)) atTop (𝓝 (dist v (v_seq n))) := by
      have h1 : Tendsto (fun k ↦ dist (v_seq (k + n)) (v_seq n)) atTop (𝓝 (dist v (v_seq n))) :=
        (hv_lim.comp (tendsto_add_atTop_nat n)).dist (tendsto_const_nhds (x := v_seq n))
      simpa only [add_comm n] using h1
    simpa [dist_eq_norm] using le_of_tendsto hlim_n (Eventually.of_forall hbd_simple)
  have hv_x₀ : ‖v - x₀‖ ≤ δ := by simpa [v_seq, seq] using hv_tail 0
  have hv_seq_bdd : ∃ R : ℝ, ∀ n, ‖v_seq n‖ ≤ R := by
    refine ⟨‖x₀‖ + δ, fun n ↦ ?_⟩
    have hn_x₀ : ‖v_seq n - x₀‖ ≤ δ := by
      have h0 : ‖v_seq n - v_seq 0‖ ≤ δ * (1 / 2 : ℝ) ^ 0 := by
        clear * - hv_step hδ
        have hsum : ∀ k, ‖v_seq k - v_seq 0‖ ≤ (δ / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            calc ‖v_seq (k + 1) - v_seq 0‖
                = ‖(v_seq (k + 1) - v_seq k) + (v_seq k - v_seq 0)‖ := by abel_nf
              _ ≤ ‖v_seq (k + 1) - v_seq k‖ + ‖v_seq k - v_seq 0‖ := norm_add_le _ _
              _ ≤ (δ / 2) * (1 / 2 : ℝ) ^ k + (δ / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i :=
                  add_le_add (hv_step k) ih
              _ = (δ / 2) * ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := by
                  rw [Finset.sum_range_succ, mul_add, add_comm ((δ / 2) * _)]
        refine (hsum n).trans ?_
        have hg : ∀ k, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
        rw [hg n]
        calc (δ / 2) * (2 - 2 * (1 / 2 : ℝ) ^ n)
            ≤ (δ / 2) * 2 := by gcongr; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) n]
          _ = δ := by ring
          _ = δ * (1 / 2 : ℝ) ^ 0 := by simp
      simpa [v_seq, seq] using h0
    calc ‖v_seq n‖ = ‖(v_seq n - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖v_seq n - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ δ + ‖x₀‖ := by gcongr
      _ = ‖x₀‖ + δ := add_comm _ _
  obtain ⟨R, hR_bdd⟩ := hv_seq_bdd
  have hsum_v : Summable (fun n ↦ lam n • v_seq n) := by
    refine Summable.of_norm_bounded (g := fun n ↦ lam n * R)
      (hasSum_half_pow.summable.mul_right R) (fun n ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
    exact mul_le_mul_of_nonneg_left (hR_bdd n) (hlam_pos n).le
  have hsum_norm_sq : Summable (fun n ↦ lam n * ‖v_seq n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hlam_pos n).le (sq_nonneg _))
      (fun n ↦ ?_) (hasSum_half_pow.summable.mul_right (R ^ 2))
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (v_seq n), hR_bdd n]) (hR_bdd n)) (hlam_pos n).le
  let v_bar : H := ∑' n, lam n • v_seq n
  let c₀ : ℝ := w * ((∑' n, lam n * ‖v_seq n‖ ^ 2) - ‖v_bar‖ ^ 2)
  let Δ : H → ℝ := fun y ↦ w * ‖y - v_bar‖ ^ 2 + c₀
  have hS_formula : ∀ n y, S_seq n y = ∑ k ∈ Finset.range n, w * lam k * ‖y - v_seq k‖ ^ 2 := by
    intro n y
    induction n with
    | zero => simp [S_seq, seq]
    | succ n ih => rw [hS_rec, ih, Finset.sum_range_succ]
  have hΔ_hasSum : ∀ y, HasSum (fun n ↦ w * lam n * ‖y - v_seq n‖ ^ 2) (Δ y) := by
    intro y
    have h1 : HasSum (fun n ↦ lam n * ‖y‖ ^ 2) (1 * ‖y‖ ^ 2) := hasSum_half_pow.mul_right _
    have h2 : HasSum (fun n ↦ (2 : ℝ) * inner ℝ y (lam n • v_seq n)) (2 * inner ℝ y v_bar) :=
      ((innerSL ℝ y).hasSum hsum_v.hasSum).mul_left 2
    have h3 : HasSum (fun n ↦ lam n * ‖v_seq n‖ ^ 2) (∑' n, lam n * ‖v_seq n‖ ^ 2) :=
      hsum_norm_sq.hasSum
    have hcomb := ((h1.sub h2).add h3).mul_left w
    have hfun_eq : (fun n ↦ w * (lam n * ‖y‖ ^ 2 - 2 * inner ℝ y (lam n • v_seq n) +
        lam n * ‖v_seq n‖ ^ 2)) = fun n ↦ w * lam n * ‖y - v_seq n‖ ^ 2 := by
      ext n
      rw [norm_sub_sq_real, inner_smul_right]
      ring
    rw [hfun_eq] at hcomb
    convert hcomb using 1
    dsimp [Δ, c₀]
    rw [norm_sub_sq_real]
    ring
  have hΔ_nn : ∀ y, 0 ≤ Δ y := fun y ↦
    (hΔ_hasSum y).nonneg fun n ↦ mul_nonneg (mul_nonneg hw_pos.le (hlam_pos n).le) (sq_nonneg _)
  have hS_le_Δ : ∀ n y, S_seq n y ≤ Δ y := by
    intro n y
    rw [hS_formula n y]
    exact ((hΔ_hasSum y).summable.sum_le_tsum (Finset.range n) (fun k _ ↦
      mul_nonneg (mul_nonneg hw_pos.le (hlam_pos k).le) (sq_nonneg _))).trans_eq
      (hΔ_hasSum y).tsum_eq
  have hΔ_v_diff : HasFDerivAt Δ ((2 * w) • innerSL ℝ (v - v_bar)) v := by
    have hsub : HasFDerivAt (fun y : H ↦ y - v_bar) (ContinuousLinearMap.id ℝ H) v :=
      (hasFDerivAt_id v).sub_const v_bar
    have hsq := (hasStrictFDerivAt_norm_sq (v - v_bar)).hasFDerivAt.comp v hsub
    have hmul := ((hasFDerivAt_const w v).mul hsq).add_const c₀
    exact hmul.congr_fderiv (by ext z; simp; ring)
  have hv_vbar : ‖v - v_bar‖ ≤ (2 / 3 : ℝ) * δ := by
    have hsum_diff : HasSum (fun n ↦ lam n • (v - v_seq n)) (v - v_bar) := by
      have hv1 : HasSum (fun n ↦ lam n • v) ((1 : ℝ) • v) := hasSum_half_pow.smul_const v
      rw [one_smul] at hv1
      simpa [smul_sub] using hv1.sub hsum_v.hasSum
    have hnorm_le : ‖v - v_bar‖ ≤ ∑' n, ‖lam n • (v - v_seq n)‖ := by
      have hsumm : Summable (fun n ↦ ‖lam n • (v - v_seq n)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hasSum_quarter_pow.summable.mul_left (δ / 2))
        rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
        calc lam n * ‖v - v_seq n‖
            ≤ lam n * (δ * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (hv_tail n) (hlam_pos n).le
          _ = (δ / 2) * (1 / 4 : ℝ) ^ n := by
              dsimp [lam]
              rw [pow_succ', show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
              ring
      exact norm_tsum_le_tsum_norm hsumm |>.trans_eq' (by rw [hsum_diff.tsum_eq])
    refine hnorm_le.trans ?_
    have hsumm_term : Summable (fun n ↦ (δ / 2) * (1 / 4 : ℝ) ^ n) :=
      hasSum_quarter_pow.summable.mul_left (δ / 2)
    have hsumm_lhs : Summable (fun n ↦ ‖lam n • (v - v_seq n)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsumm_term
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
      calc lam n * ‖v - v_seq n‖ ≤ lam n * (δ * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hv_tail n) (hlam_pos n).le
        _ = (δ / 2) * (1 / 4 : ℝ) ^ n := by
            dsimp [lam]
            rw [pow_succ', show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
            ring
    have htsum_le : ∑' n, ‖lam n • (v - v_seq n)‖ ≤ ∑' n, (δ / 2) * (1 / 4 : ℝ) ^ n :=
      Summable.tsum_le_tsum (fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
        calc lam n * ‖v - v_seq n‖ ≤ lam n * (δ * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (hv_tail n) (hlam_pos n).le
          _ = (δ / 2) * (1 / 4 : ℝ) ^ n := by
              dsimp [lam]
              rw [pow_succ', show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
              ring)
        hsumm_lhs hsumm_term
    refine htsum_le.trans_eq ?_
    rw [(hasSum_quarter_pow.mul_left (δ / 2)).tsum_eq]
    ring
  let Δ' : StrongDual ℝ H := (2 * w) • innerSL ℝ (v - v_bar)
  have hΔ'_norm : ‖Δ'‖ ≤ 11 * ε / δ := by
    have h1 : ‖Δ'‖ ≤ 2 * w * ‖v - v_bar‖ := by
      dsimp [Δ']
      rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    calc ‖Δ'‖ ≤ 2 * w * ‖v - v_bar‖ := h1
      _ ≤ 2 * (8 * ε / (δ ^ 2)) * ((2 / 3 : ℝ) * δ) := by
          gcongr
      _ = (32 / 3 : ℝ) * ε / δ := by field_simp [hδ.ne']; ring
      _ ≤ 11 * ε / δ := by gcongr; norm_num
  have hφ_v_le_x₀ : φ v ≤ φ x₀ := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ n in atTop, (r : EReal) < φ (v_seq n) :=
      hv_lim.eventually (hlsc v (r : EReal) hr2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hInvN := (seq N).2
    have hφ_le_x₀ : φ (v_seq N) ≤ φ x₀ := by
      have h1 : φ (v_seq N) + ((0 : ℝ) : EReal) ≤ φ (v_seq N) + (S_seq N (v_seq N) : EReal) :=
        add_le_add (le_refl (φ (v_seq N))) (EReal.coe_le_coe_iff.mpr (hInvN.1 _))
      simpa using h1.trans hInvN.2.2.1
    exact lt_irrefl (r : EReal) (lt_trans (lt_of_lt_of_le (hN N le_rfl) hφ_le_x₀) hr1)
  have hv_top : φ v ≠ ⊤ := fun htop ↦ hfin (top_le_iff.mp (htop ▸ hφ_v_le_x₀))
  have hmin : ∀ y, φ v + (Δ v : EReal) ≤ φ y + (Δ y : EReal) := by
    intro y
    by_cases hy_top : φ y = ⊤
    · simp [hy_top]
    have hN_bound : ∀ N : ℕ, φ v + (S_seq N v : EReal) ≤ φ y + (Δ y : EReal) := by
      intro N
      by_contra hnot
      have hlt := lt_of_not_ge hnot
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      have hS_N_cont : Continuous (S_seq N) := by
        have heq : S_seq N = fun z ↦ ∑ k ∈ Finset.range N, w * lam k * ‖z - v_seq k‖ ^ 2 := by
          ext z; exact hS_formula N z
        rw [heq]
        exact continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
      have hev_gt : ∀ᶠ n in atTop, (r : EReal) < φ (v_seq n) + (S_seq N (v_seq n) : EReal) := by
        have hlt_φ : ((r - S_seq N v : ℝ) : EReal) < φ v := by
          have hv_b : φ v ≠ ⊥ := hbot v
          generalize hzv : φ v = zv at hv_b hr2 ⊢
          induction zv with
          | bot => exact False.elim (hv_b rfl)
          | top => exact EReal.coe_lt_top _
          | coe a =>
            rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hr2
            rw [EReal.coe_lt_coe_iff]
            linarith
        obtain ⟨r_φ, hr_φ1, hr_φ2⟩ := EReal.exists_between_coe_real hlt_φ
        have hr_φ_add : r < r_φ + S_seq N v := by
          have hr1_real := EReal.coe_lt_coe_iff.mp hr_φ1
          linarith
        have h1 : ∀ᶠ n in atTop, (r_φ : EReal) < φ (v_seq n) :=
          hv_lim.eventually (hlsc v (r_φ : EReal) hr_φ2)
        have h2 : ∀ᶠ n in atTop, r - r_φ < S_seq N (v_seq n) :=
          (hS_N_cont.tendsto v |>.comp hv_lim).eventually
            (Ioi_mem_nhds (by linarith))
        filter_upwards [h1, h2] with n hn1 hn2
        have hn_bot : φ (v_seq n) ≠ ⊥ := hbot (v_seq n)
        generalize hval : φ (v_seq n) = z at hn1 hn_bot ⊢
        induction z with
        | bot => exact False.elim (hn_bot rfl)
        | top => simp
        | coe s =>
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
          rw [EReal.coe_lt_coe_iff] at hn1
          linarith
      have hS_mono : ∀ n ≥ N, S_seq N (v_seq n) ≤ S_seq n (v_seq n) := by
        intro n hn
        rw [hS_formula N, hS_formula n]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ ↦
          mul_nonneg (mul_nonneg hw_pos.le (hlam_pos k).le) (sq_nonneg _)
      have hy_fin : φ y + (Δ y : EReal) ≠ ⊤ := EReal.add_ne_top hy_top (EReal.coe_ne_top _)
      have hy_bot : φ y + (Δ y : EReal) ≠ ⊥ := by
        intro h
        rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_add] at h
        exact EReal.coe_ne_bot _ h
      have h_upper : ∀ n ≥ N, φ (v_seq n) + (S_seq N (v_seq n) : EReal) ≤
          φ y + (Δ y : EReal) + (del n : EReal) := by
        intro n hn
        have hInv_n := (seq n).2
        have hS_hm_n : ∀ z, (m : EReal) ≤ φ z + (S_seq n z : EReal) := fun z ↦ by
          have h1 : (m : EReal) + ((0 : ℝ) : EReal) ≤ φ z + (S_seq n z : EReal) :=
            add_le_add (hm z) (EReal.coe_le_coe_iff.mpr (hInv_n.1 z))
          simpa using h1
        have hfin_n : φ (v_seq n) + (S_seq n (v_seq n) : EReal) ≠ ⊤ :=
          EReal.add_ne_top hInv_n.2.1 (EReal.coe_ne_top _)
        have hbot_n : φ (v_seq n) + (S_seq n (v_seq n) : EReal) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m) (hS_hm_n _))
        have hcoe_I_n := ereal_coe_iInf_eq hS_hm_n hfin_n
        have hI_le_y : (⨅ z : H, φ z + (S_seq n z : EReal)) ≤ φ y + (Δ y : EReal) :=
          (iInf_le _ y).trans (add_le_add (le_refl (φ y)) (EReal.coe_le_coe_iff.mpr (hS_le_Δ n y)))
        have hgap_n := hInv_n.2.2.2
        have hle1 : φ (v_seq n) + (S_seq n (v_seq n) : EReal) ≤
            (⨅ z : H, φ z + (S_seq n z : EReal)) + (del n : EReal) := by
          rw [← EReal.coe_toReal hfin_n hbot_n, ← hcoe_I_n, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          exact hgap_n
        calc φ (v_seq n) + (S_seq N (v_seq n) : EReal)
            ≤ φ (v_seq n) + (S_seq n (v_seq n) : EReal) :=
              add_le_add (le_refl _) (EReal.coe_le_coe_iff.mpr (hS_mono n hn))
          _ ≤ (⨅ z : H, φ z + (S_seq n z : EReal)) + (del n : EReal) := hle1
          _ ≤ φ y + (Δ y : EReal) + (del n : EReal) := add_le_add hI_le_y (le_refl _)
      have hr_gt_real : (φ y + (Δ y : EReal)).toReal < r := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hy_fin hy_bot]
        exact hr1
      have hdel_lim : Tendsto del atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa [del] using h1.const_mul ε
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev_gt
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        (hdel_lim.eventually (Iio_mem_nhds (sub_pos.mpr hr_gt_real)))
      let K := max N (max M₁ M₂)
      have hK_gt : (r : EReal) < φ (v_seq K) + (S_seq N (v_seq K) : EReal) :=
        hM₁ K ((le_max_left M₁ M₂).trans (le_max_right N _))
      have hK_le := h_upper K (le_max_left N _)
      have hK_del : del K < r - (φ y + (Δ y : EReal)).toReal :=
        hM₂ K ((le_max_right M₁ M₂).trans (le_max_right N _))
      have hK_lt : φ y + (Δ y : EReal) + (del K : EReal) < (r : EReal) := by
        rw [← EReal.coe_toReal hy_fin hy_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      exact (lt_trans (lt_of_lt_of_le hK_gt hK_le) hK_lt).false
    have hadd_lim : Tendsto (fun N : ℕ ↦ φ v + (S_seq N v : EReal)) atTop
        (𝓝 (φ v + (Δ v : EReal))) := by
      have hreal_lim : Tendsto (fun N : ℕ ↦ (((φ v).toReal + S_seq N v : ℝ) : EReal)) atTop
          (𝓝 (((φ v).toReal + Δ v : ℝ) : EReal)) := by
        have hsum_v_lim : Tendsto (fun N : ℕ ↦ S_seq N v) atTop (𝓝 (Δ v)) := by
          simpa only [hS_formula _ v] using (hΔ_hasSum v).tendsto_sum_nat
        exact (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.add hsum_v_lim)
      have heq1 : (fun N : ℕ ↦ (((φ v).toReal + S_seq N v : ℝ) : EReal)) =
          fun N : ℕ ↦ φ v + (S_seq N v : EReal) := by
        ext N
        rw [EReal.coe_add, EReal.coe_toReal hv_top (hbot v)]
      have heq2 : (((φ v).toReal + Δ v : ℝ) : EReal) = φ v + (Δ v : EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal hv_top (hbot v)]
      rwa [← heq1, ← heq2]
    exact le_of_tendsto hadd_lim (Eventually.of_forall hN_bound)
  exact ⟨v, Δ, Δ', hv_x₀, hbot v, hv_top, hφ_v_le_x₀, hΔ_v_diff, hΔ'_norm, hΔ_nn, hmin⟩

end BorweinPreiss

section FuzzyFrechetSum

lemma lowerSemicontinuous_coe_add_indicator_compl {E : Type*} [TopologicalSpace E]
    {B : Set E} (hB : IsClosed B) {f : E → ℝ} (hf : ContinuousOn f B) :
    LowerSemicontinuous (fun y ↦ (f y : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | bot =>
    have hempty : (fun y ↦ (f y : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) y) ⁻¹' Iic ⊥ = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      by_cases hy : y ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · simp [Set.indicator_of_mem (Set.mem_compl hy)]
    rw [hempty]
    exact isClosed_empty
  | top =>
    simp
  | coe r =>
    have heq : (fun y ↦ (f y : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) y) ⁻¹' Iic (r : EReal) =
        {y ∈ B | f y ≤ r} := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      by_cases hy : y ∈ B
      · simp [hy]
      · simp [hy]
    rw [heq]
    exact (hf.preimage_isClosed_of_isClosed hB isClosed_Iic)

lemma lowerSemicontinuous_ereal_add {E : Type*} [TopologicalSpace E]
    {f g : E → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ y, f y ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) :
    LowerSemicontinuous (fun y ↦ f y + g y) := by
  intro x a ha
  induction a with
  | bot =>
    filter_upwards with y
    rw [gt_iff_lt, bot_lt_iff_ne_bot]
    intro h
    rcases EReal.add_eq_bot_iff.mp h with h1 | h1
    · exact hf_bot y h1
    · exact hg_bot y h1
  | top => exact False.elim (not_top_lt ha)
  | coe r =>
    have hfx_bot := hf_bot x
    have hgx_bot := hg_bot x
    have hex_pair : ∃ r₁ r₂ : ℝ, r < r₁ + r₂ ∧ (r₁ : EReal) < f x ∧ (r₂ : EReal) < g x := by
      generalize hfx : f x = z₁ at ha hfx_bot
      generalize hgx : g x = z₂ at ha hgx_bot
      induction z₁ with
      | bot => exact False.elim (hfx_bot rfl)
      | top =>
        induction z₂ with
        | bot => exact False.elim (hgx_bot rfl)
        | top => exact ⟨r + 1, 1, by linarith, EReal.coe_lt_top _, EReal.coe_lt_top _⟩
        | coe s₂ =>
          exact ⟨r - s₂ + 2, s₂ - 1, by linarith, EReal.coe_lt_top _,
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | coe s₁ =>
        induction z₂ with
        | bot => exact False.elim (hgx_bot rfl)
        | top =>
          exact ⟨s₁ - 1, r - s₁ + 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_top _⟩
        | coe s₂ =>
          dsimp at ha
          rw [gt_iff_lt, hfx, hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          let δ := (s₁ + s₂ - r) / 3
          exact ⟨s₁ - δ, s₂ - δ, by dsimp [δ]; linarith,
            EReal.coe_lt_coe_iff.mpr (by dsimp [δ]; linarith),
            EReal.coe_lt_coe_iff.mpr (by dsimp [δ]; linarith)⟩
    obtain ⟨r₁, r₂, hr12, hlt1, hlt2⟩ := hex_pair
    filter_upwards [hf x (r₁ : EReal) hlt1, hg x (r₂ : EReal) hlt2] with y hy1 hy2
    have hy1_bot := hf_bot y
    have hy2_bot := hg_bot y
    generalize f y = z₁ at hy1 hy1_bot ⊢
    generalize g y = z₂ at hy2 hy2_bot ⊢
    induction z₁ with
    | bot => exact False.elim (hy1_bot rfl)
    | top =>
      induction z₂ with
      | bot => exact False.elim (hy2_bot rfl)
      | top => simp
      | coe s₂ => simp
    | coe s₁ =>
      induction z₂ with
      | bot => exact False.elim (hy2_bot rfl)
      | top => simp
      | coe s₂ =>
        rw [gt_iff_lt, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hy1 hy2
        linarith

lemma lowerSemicontinuous_indicator_compl_of_isClosed {E : Type*} [TopologicalSpace E]
    {B : Set E} (hB : IsClosed B) :
    LowerSemicontinuous (Bᶜ.indicator (fun _ ↦ (⊤ : EReal))) := by
  have heq : Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) =
      fun y ↦ ((0 : ℝ) : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) y := by
    ext y
    by_cases hy : y ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  rw [heq]
  exact lowerSemicontinuous_coe_add_indicator_compl hB continuousOn_const

private noncomputable def boolPiLpPair {H : Type*}
    (x₁ x₂ : H) : PiLp 2 (fun _ : Bool ↦ H) :=
  WithLp.toLp 2 (fun b : Bool ↦ if b then x₂ else x₁)

private lemma boolPiLpPair_ofLp_false {H : Type*}
    (x₁ x₂ : H) : (boolPiLpPair x₁ x₂).ofLp false = x₁ := rfl

private lemma boolPiLpPair_ofLp_true {H : Type*}
    (x₁ x₂ : H) : (boolPiLpPair x₁ x₂).ofLp true = x₂ := rfl

private noncomputable def boolPiLpInl (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    H →L[ℝ] PiLp 2 (fun _ : Bool ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun b : Bool ↦ if b then 0 else x)
      map_add' := fun x y ↦ by ext b; cases b <;> simp
      map_smul' := fun c x ↦ by ext b; cases b <;> simp }
    1 (fun x ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq (norm_nonneg x)])

private noncomputable def boolPiLpInr (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    H →L[ℝ] PiLp 2 (fun _ : Bool ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun b : Bool ↦ if b then x else 0)
      map_add' := fun x y ↦ by ext b; cases b <;> simp
      map_smul' := fun c x ↦ by ext b; cases b <;> simp }
    1 (fun x ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq (norm_nonneg x)])

private lemma norm_boolPiLpInl_le (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ‖boolPiLpInl H‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_boolPiLpInr_le (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ‖boolPiLpInr H‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma boolPiLpPair_eq_add_inl {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x₁ x₂ : H) :
    boolPiLpPair x₁ x₂ = boolPiLpPair 0 x₂ + boolPiLpInl H x₁ := by
  ext b; cases b <;> simp [boolPiLpPair, boolPiLpInl]

private lemma boolPiLpPair_eq_add_inr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x₁ x₂ : H) :
    boolPiLpPair x₁ x₂ = boolPiLpPair x₁ 0 + boolPiLpInr H x₂ := by
  ext b; cases b <;> simp [boolPiLpPair, boolPiLpInr]

private lemma two_mul_norm_sub_sq_quad (k : ℝ) (hk : 0 < k) (L d : ℝ) :
    -(L ^ 2 / (2 * k)) ≤ (k / 2) * d ^ 2 - L * d := by
  have hsq : 0 ≤ (Real.sqrt (k / 2) * d - L / Real.sqrt (2 * k)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (k / 2) ^ 2 = k / 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (k / 2) * Real.sqrt (2 * k) = k := by
    rw [← Real.sqrt_mul (by positivity), show (k / 2) * (2 * k) = k ^ 2 by ring,
      Real.sqrt_sq hk.le]
  have hcross : 2 * (Real.sqrt (k / 2) * d) * (L / Real.sqrt (2 * k)) = L * d := by
    have hs : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc 2 * (Real.sqrt (k / 2) * d) * (L / Real.sqrt (2 * k))
        = 2 * (Real.sqrt (k / 2) * Real.sqrt (2 * k)) * L * d / (Real.sqrt (2 * k) ^ 2) := by
            field_simp [hs]
      _ = 2 * k * L * d / (2 * k) := by rw [h3, h2]
      _ = L * d := by field_simp [hk.ne']
  nlinarith [show (Real.sqrt (k / 2) * d - L / Real.sqrt (2 * k)) ^ 2 =
    (k / 2) * d ^ 2 - L * d + L ^ 2 / (2 * k) by
      rw [sub_sq, mul_pow, h1, div_pow, h2, hcross]]

/-- **Fuzzy Fréchet sum rule on Hilbert spaces** `[mordukhovich2006]`:
on an arbitrary real Hilbert space `H`, if `f : H → ℝ` is locally Lipschitz at `x₀`,
`φ : H → EReal` is lower semicontinuous and never takes `⊥`, and `ξ ∈ frechetSubdiff (f + φ) x₀`,
then for every `ε > 0` there exist `x₁, x₂ ∈ Metric.ball x₀ ε`, `ξ₁ ∈ frechetSubdiff f x₁`,
and `ξ₂ ∈ frechetSubdiff φ x₂` with `|f x₁ - f x₀| < ε`, `|(φ x₂).toReal - (φ x₀).toReal| < ε`,
and `‖ξ - (ξ₁ + ξ₂)‖ < ε`. -/
@[main_result, cite mordukhovich2006 "Theorem 2.33, Fuzzy Fréchet sum rule"]
theorem frechetSubdiff_fuzzy_sum_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {φ : H → EReal} {x₀ : H} {ξ : H →L[ℝ] ℝ}
    (hf : IsLocallyLipschitzAt f x₀)
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_bot : ∀ y, φ y ≠ ⊥)
    (hξ : ξ ∈ frechetSubdiff (fun y ↦ (f y : EReal) + φ y) x₀) :
    ∀ ε > 0, ∃ x₁ x₂ : H, ∃ ξ₁ ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x₁,
      ∃ ξ₂ ∈ frechetSubdiff φ x₂,
      ‖x₁ - x₀‖ < ε ∧ ‖x₂ - x₀‖ < ε ∧
      |f x₁ - f x₀| < ε ∧ |(φ x₂).toReal - (φ x₀).toReal| < ε ∧
      ‖ξ - (ξ₁ + ξ₂)‖ < ε := by
  intro ε hε
  let f₀ : H → ℝ := fun y ↦ f y - ξ (y - x₀)
  have h0_mem : (0 : StrongDual ℝ H) ∈ frechetSubdiff (fun y ↦ (f₀ y : EReal) + φ y) x₀ := by
    have hshift : (fun y ↦ (f₀ y : EReal) + φ y) =
        fun y ↦ ((f y : EReal) + φ y) + ((-ξ (y - x₀) : ℝ) : EReal) := by
      ext y
      have hy_bot : φ y ≠ ⊥ := hφ_bot y
      generalize φ y = z at hy_bot ⊢
      induction z with
      | bot => exact False.elim (hy_bot rfl)
      | top =>
        dsimp [f₀]
        rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_add_top, EReal.top_add_coe]
      | coe s =>
        dsimp [f₀]
        rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add]
        congr 1
        ring
    rw [hshift]
    have hder : HasFDerivAt (fun y ↦ -ξ (y - x₀)) (-ξ) x₀ := by
      have h1 : HasFDerivAt (fun y : H ↦ ξ (y - x₀)) ξ x₀ :=
        (ξ.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).congr_fderiv
          (ContinuousLinearMap.comp_id ξ)
      exact h1.neg
    rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hder]
    simpa using hξ
  have hφ_x₀_top : φ x₀ ≠ ⊤ := by
    intro htop
    have hsum_top : (f x₀ : EReal) + φ x₀ = ⊤ := by simp [htop]
    exact hξ.2.1 hsum_top
  have hφ_x₀_bot : φ x₀ ≠ ⊥ := hφ_bot x₀
  obtain ⟨K, hKf⟩ := hf
  rcases (isLocallyLipschitzWithAt_iff).1 hKf with ⟨hK_nn, U_f, hUf, hLip_f⟩
  let L : ℝ := K + ‖ξ‖ + 1
  have hL_pos : 0 < L := by positivity
  obtain ⟨r_lip, hr_lip_pos, hr_lip_sub⟩ := Metric.mem_nhds_iff.mp hUf
  have hf₀_lip : ∀ u ∈ Metric.ball x₀ r_lip, ∀ v ∈ Metric.ball x₀ r_lip,
      |f₀ u - f₀ v| ≤ L * ‖u - v‖ := by
    intro u hu v hv
    have hf_bd := hLip_f u (hr_lip_sub hu) v (hr_lip_sub hv)
    have hξ_eq : ξ (u - x₀) - ξ (v - x₀) = ξ (u - v) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    have hdiff_eq : f₀ u - f₀ v = (f u - f v) - ξ (u - v) := by
      dsimp [f₀]
      rw [← hξ_eq]
      ring
    rw [hdiff_eq]
    calc |(f u - f v) - ξ (u - v)|
        ≤ |f u - f v| + |ξ (u - v)| := abs_sub _ _
      _ ≤ K * ‖u - v‖ + ‖ξ‖ * ‖u - v‖ := add_le_add hf_bd (ξ.le_opNorm _)
      _ ≤ L * ‖u - v‖ := by dsimp [L]; nlinarith [norm_nonneg (u - v)]
  let η : ℝ := ε / 100
  have hη_pos : 0 < η := by positivity
  have hfr_nhds := h0_mem.2.2 η hη_pos
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hfr_nhds
  have hφ_lsc_nhds : ∀ᶠ y in 𝓝 x₀, (((φ x₀).toReal - ε / 4 : ℝ) : EReal) < φ y :=
    hφ_lsc x₀ _ (by
      change (((φ x₀).toReal - ε / 4 : ℝ) : EReal) < φ x₀
      conv_rhs => rw [← EReal.coe_toReal hφ_x₀_top hφ_x₀_bot]
      rw [EReal.coe_lt_coe_iff]
      linarith)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hφ_lsc_nhds
  let r₀ : ℝ := min (r_lip / 2) (min (ε / (4 * (K + ‖ξ‖ + 1))) (min (ε / 2)
    (min (r₁ / 2) (r₂ / 2))))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lip : r₀ < r_lip := by
    calc r₀ ≤ r_lip / 2 := min_le_left _ _
      _ < r_lip := half_lt_self hr_lip_pos
  have hr₀_r₁ : r₀ < r₁ := by
    calc r₀ ≤ r₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
      _ < r₁ := half_lt_self hr₁_pos
  have hr₀_r₂ : r₀ < r₂ := by
    calc r₀ ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
      _ < r₂ := half_lt_self hr₂_pos
  have hr₀_ε2 : r₀ ≤ ε / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_Lε4 : L * r₀ ≤ ε / 4 := by
    have hr₀_L : r₀ ≤ ε / (4 * L) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc L * r₀ ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left hr₀_L hL_pos.le
      _ = ε / 4 := by field_simp [hL_pos.ne']
  let B : Set H := Metric.closedBall x₀ r₀
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_sub_lip : B ⊆ Metric.ball x₀ r_lip := Metric.closedBall_subset_ball hr₀_lip
  have hB_sub_r₁ : B ⊆ Metric.ball x₀ r₁ := Metric.closedBall_subset_ball hr₀_r₁
  have hB_sub_r₂ : B ⊆ Metric.ball x₀ r₂ := Metric.closedBall_subset_ball hr₀_r₂
  let ε_BP : ℝ := (ε / 50) * r₀
  let δ_BP : ℝ := r₀ / 2
  have hε_BP : 0 < ε_BP := by positivity
  have hδ_BP : 0 < δ_BP := by positivity
  obtain ⟨k_nat, hk_nat⟩ := exists_nat_gt (L ^ 2 / ((ε / 100) * r₀))
  let k : ℝ := (k_nat : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hk_quad : L ^ 2 / (2 * k) < (ε / 200) * r₀ := by
    have hk_gt : L ^ 2 / ((ε / 100) * r₀) < k := hk_nat.trans (lt_add_one _)
    rw [div_lt_iff₀ (by positivity)] at hk_gt
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let P := PiLp 2 (fun _ : Bool ↦ H)
  let z₀ : P := boolPiLpPair x₀ x₀
  let Φ : P → EReal := fun z ↦
    ((f₀ (z.ofLp false) : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp false)) +
    ((φ (z.ofLp true) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp true)) +
      ((k / 2 * ‖z.ofLp false - z.ofLp true‖ ^ 2 : ℝ) : EReal))
  have hf₀_cont : ContinuousOn f₀ B := by
    rw [Metric.continuousOn_iff]
    intro y hy δ_c hδ_c
    refine ⟨δ_c / L, by positivity, fun z hz hdist ↦ ?_⟩
    calc dist (f₀ z) (f₀ y) = |f₀ z - f₀ y| := Real.dist_eq _ _
      _ ≤ L * ‖z - y‖ := hf₀_lip z (hB_sub_lip hz) y (hB_sub_lip hy)
      _ = L * dist z y := by rw [dist_eq_norm]
      _ < L * (δ_c / L) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = δ_c := by field_simp [hL_pos.ne']
  have hΦ_lsc : LowerSemicontinuous Φ := by
    have h1 : LowerSemicontinuous (fun z : P ↦ (f₀ (z.ofLp false) : EReal) +
        Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp false)) :=
      (lowerSemicontinuous_coe_add_indicator_compl hB_closed hf₀_cont).comp
        (PiLp.continuous_apply 2 (fun _ : Bool ↦ H) false)
    have h2 : LowerSemicontinuous (fun z : P ↦ φ (z.ofLp true) +
        Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp true)) :=
      (lowerSemicontinuous_ereal_add hφ_lsc
        (lowerSemicontinuous_indicator_compl_of_isClosed hB_closed)
        hφ_bot (fun y ↦ by
          by_cases hy : y ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy])).comp
        (PiLp.continuous_apply 2 (fun _ : Bool ↦ H) true)
    have h3 : LowerSemicontinuous
        (fun z : P ↦ ((k / 2 * ‖z.ofLp false - z.ofLp true‖ ^ 2 : ℝ) : EReal)) := by
      refine Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp ?_)
      exact continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : Bool ↦ H) false).sub
        (PiLp.continuous_apply 2 (fun _ : Bool ↦ H) true)).norm.pow 2)
    have h23 : LowerSemicontinuous (fun z : P ↦
        (φ (z.ofLp true) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp true)) +
          ((k / 2 * ‖z.ofLp false - z.ofLp true‖ ^ 2 : ℝ) : EReal)) := by
      refine lowerSemicontinuous_ereal_add h2 h3 ?_ (fun _ ↦ EReal.coe_ne_bot _)
      intro z
      by_cases hz : z.ofLp true ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), hφ_bot]
      · rw [Set.indicator_of_mem (Set.mem_compl hz), EReal.add_top_of_ne_bot (hφ_bot _)]
        exact fun hbot' ↦ absurd hbot' (by simp)
    refine lowerSemicontinuous_ereal_add h1 h23 ?_ ?_
    · intro z
      by_cases hz : z.ofLp false ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)]
      · simp [Set.indicator_of_mem (Set.mem_compl hz)]
    · intro z
      have hne : φ (z.ofLp true) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z.ofLp true) ≠ ⊥ := by
        by_cases hz : z.ofLp true ∈ B
        · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), hφ_bot]
        · rw [Set.indicator_of_mem (Set.mem_compl hz), EReal.add_top_of_ne_bot (hφ_bot _)]
          exact fun hbot' ↦ absurd hbot' (by simp)
      intro h
      rw [EReal.add_eq_bot_iff] at h
      rcases h with h' | h'
      · exact hne h'
      · exact EReal.coe_ne_bot _ h'
  have hΦ_bot : ∀ z, Φ z ≠ ⊥ := by
    intro z h
    rw [EReal.add_eq_bot_iff] at h
    rcases h with h1 | h2
    · by_cases hz : z.ofLp false ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)] at h1
      · simp [Set.indicator_of_mem (Set.mem_compl hz)] at h1
    · rw [EReal.add_eq_bot_iff] at h2
      rcases h2 with h21 | h22
      · by_cases hz : z.ofLp true ∈ B
        · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), hφ_bot] at h21
        · simp [Set.indicator_of_mem (Set.mem_compl hz), hφ_bot] at h21
      · exact EReal.coe_ne_bot _ h22
  have hz₀_false : z₀.ofLp false = x₀ := by simp [z₀, boolPiLpPair]
  have hz₀_true : z₀.ofLp true = x₀ := by simp [z₀, boolPiLpPair]
  have hx₀_B : x₀ ∈ B := Metric.mem_closedBall_self hr₀_pos.le
  have hΦ_z₀ : Φ z₀ = (f₀ x₀ : EReal) + φ x₀ := by
    dsimp [Φ]
    rw [hz₀_false, hz₀_true]
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀_B)]
  have hΦ_fin : Φ z₀ ≠ ⊤ := by
    rw [hΦ_z₀]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hφ_x₀_top
  have hΦ_toReal : (Φ z₀).toReal = f₀ x₀ + (φ x₀).toReal := by
    conv_lhs =>
      rw [hΦ_z₀, ← EReal.coe_toReal hφ_x₀_top hφ_x₀_bot, ← EReal.coe_add, EReal.toReal_coe]
  have hΦ_approx : ∀ z, ((Φ z₀).toReal - ε_BP : EReal) ≤ Φ z := by
    intro z
    by_cases hz1 : z.ofLp false ∈ B
    · by_cases hz2 : z.ofLp true ∈ B
      · have hfr := hr₁_sub (hB_sub_r₁ hz2)
        have hfr_toReal : ((f₀ x₀ + (φ x₀).toReal - η * ‖z.ofLp true - x₀‖ : ℝ) : EReal) ≤
            (f₀ (z.ofLp true) : EReal) + φ (z.ofLp true) := by
          have h0_at : ((f₀ x₀ : EReal) + φ x₀).toReal + (0 : StrongDual ℝ H) (z.ofLp true - x₀) -
              η * ‖z.ofLp true - x₀‖ =
              f₀ x₀ + (φ x₀).toReal - η * ‖z.ofLp true - x₀‖ := by
            conv_lhs =>
              rw [← EReal.coe_toReal hφ_x₀_top hφ_x₀_bot, ← EReal.coe_add, EReal.toReal_coe]
            simp
          simpa [← h0_at] using hfr
        have hφ2_bot : φ (z.ofLp true) ≠ ⊥ := hφ_bot (z.ofLp true)
        have hlip12 :
            -(L * ‖z.ofLp false - z.ofLp true‖) ≤ f₀ (z.ofLp false) - f₀ (z.ofLp true) := by
          have h1 :=
            abs_le.mp (hf₀_lip (z.ofLp false) (hB_sub_lip hz1) (z.ofLp true) (hB_sub_lip hz2))
          exact h1.1
        have hquad := two_mul_norm_sub_sq_quad k hk_pos L ‖z.ofLp false - z.ofLp true‖
        have hnorm2 : ‖z.ofLp true - x₀‖ ≤ r₀ := by
          simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz2
        have hη_bd : η * ‖z.ofLp true - x₀‖ ≤ (ε / 100) * r₀ :=
          mul_le_mul_of_nonneg_left hnorm2 hη_pos.le
        have hΦ_eq_real : Φ z = ((f₀ (z.ofLp false) : EReal) + φ (z.ofLp true)) +
            ((k / 2 * ‖z.ofLp false - z.ofLp true‖ ^ 2 : ℝ) : EReal) := by
          dsimp [Φ]
          rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz1),
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz2)]
          simp [add_assoc]
        rw [hΦ_eq_real, hΦ_toReal]
        generalize hφv : φ (z.ofLp true) = zv at hfr_toReal hφ2_bot ⊢
        induction zv with
        | bot => exact False.elim (hφ2_bot rfl)
        | top =>
          rw [EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
        | coe s =>
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hfr_toReal
          rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          have hsum_eps : (ε / 100) * r₀ + (ε / 200) * r₀ ≤ ε_BP := by
            dsimp [ε_BP]; nlinarith
          linarith
      · suffices htop : Φ z = ⊤ by rw [htop]; exact le_top
        dsimp [Φ]
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz1), add_zero,
          Set.indicator_of_mem (Set.mem_compl hz2), EReal.add_top_of_ne_bot (hφ_bot _),
          EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _),
          EReal.coe_add_top]
    · suffices htop : Φ z = ⊤ by rw [htop]; exact le_top
      dsimp [Φ]
      rw [Set.indicator_of_mem (Set.mem_compl hz1), EReal.coe_add_top, EReal.top_add_of_ne_bot]
      intro hbot
      rcases EReal.add_eq_bot_iff.mp hbot with h1 | h2
      · by_cases hz2 : z.ofLp true ∈ B
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz2), add_zero] at h1
          exact hφ_bot _ h1
        · rw [Set.indicator_of_mem (Set.mem_compl hz2), EReal.add_top_of_ne_bot (hφ_bot _)] at h1
          exact absurd h1 (by simp)
      · rw [← EReal.coe_mul] at h2
        exact EReal.coe_ne_bot _ h2
  obtain ⟨v, Δ, Δ', hv_z₀, _, _, hΦ_v_le, hΔ_diff, hΔ'_norm, _, hΦ_min⟩ :=
    borwein_preiss_smooth_variational hε_BP hδ_BP hΦ_lsc hΦ_bot hΦ_fin
      ⟨(Φ z₀).toReal - ε_BP, hΦ_approx⟩ hΦ_approx
  let x₁ : H := v.ofLp false
  let x₂ : H := v.ofLp true
  have hx₁_ball : ‖x₁ - x₀‖ ≤ δ_BP := by
    calc ‖x₁ - x₀‖ = ‖(v - z₀).ofLp false‖ := by dsimp [x₁]; rw [PiLp.sub_apply, hz₀_false]
      _ ≤ ‖v - z₀‖ := PiLp.norm_apply_le _ _
      _ ≤ δ_BP := hv_z₀
  have hx₂_ball : ‖x₂ - x₀‖ ≤ δ_BP := by
    calc ‖x₂ - x₀‖ = ‖(v - z₀).ofLp true‖ := by dsimp [x₂]; rw [PiLp.sub_apply, hz₀_true]
      _ ≤ ‖v - z₀‖ := PiLp.norm_apply_le _ _
      _ ≤ δ_BP := hv_z₀
  have hx₁_B : x₁ ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₁_ball.trans_lt (half_lt_self hr₀_pos)
  have hx₂_B : x₂ ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₂_ball.trans_lt (half_lt_self hr₀_pos)
  have hx₁_ε : ‖x₁ - x₀‖ < ε := hx₁_ball.trans_lt (by dsimp [δ_BP]; linarith)
  have hx₂_ε : ‖x₂ - x₀‖ < ε := hx₂_ball.trans_lt (by dsimp [δ_BP]; linarith)
  let g₁ : H → ℝ := fun y ↦ (k / 2) * ‖y - x₂‖ ^ 2 + Δ (boolPiLpPair y x₂)
  have hg₁_deriv : HasFDerivAt g₁
      (k • innerSL ℝ (x₁ - x₂) + Δ'.comp (boolPiLpInl H)) x₁ := by
    have hsub : HasFDerivAt (fun y : H ↦ y - x₂) (ContinuousLinearMap.id ℝ H) x₁ :=
      (hasFDerivAt_id x₁).sub_const x₂
    have hsq := (hasStrictFDerivAt_norm_sq (x₁ - x₂)).hasFDerivAt.comp x₁ hsub
    have hq : HasFDerivAt (fun y : H ↦ (k / 2) * ‖y - x₂‖ ^ 2) (k • innerSL ℝ (x₁ - x₂)) x₁ := by
      have hm := (hasFDerivAt_const (k / 2) x₁).mul hsq
      refine hm.congr_fderiv (by ext w; simp; ring)
    have hΔ1 : HasFDerivAt (fun y : H ↦ Δ (boolPiLpPair y x₂))
        (Δ'.comp (boolPiLpInl H)) x₁ := by
      have hpair : (fun y : H ↦ Δ (boolPiLpPair y x₂)) =
          fun y ↦ Δ (boolPiLpPair 0 x₂ + boolPiLpInl H y) :=
        funext fun y ↦ congrArg Δ (boolPiLpPair_eq_add_inl y x₂)
      rw [hpair]
      have hl : HasFDerivAt (fun y : H ↦ boolPiLpPair 0 x₂ + boolPiLpInl H y)
          (boolPiLpInl H) x₁ := (boolPiLpInl H).hasFDerivAt.const_add _
      have hv_eq : boolPiLpPair 0 x₂ + boolPiLpInl H x₁ = v := by
        rw [← boolPiLpPair_eq_add_inl x₁ x₂]
        ext b; cases b <;> simp [boolPiLpPair, x₁, x₂]
      exact (hv_eq ▸ hΔ_diff).comp x₁ hl
    exact hq.add hΔ1
  have hlocal_min₁ : IsLocalMin (fun y : H ↦ (f₀ y : EReal) + (g₁ y : EReal)) x₁ := by
    have hr1_sub_pos : 0 < r₀ - ‖x₁ - x₀‖ :=
      sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hx₁_B)
    filter_upwards [Metric.ball_mem_nhds x₁ hr1_sub_pos] with y hy
    have hy_B : y ∈ B := by
      dsimp [B]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_of_lt (calc ‖y - x₀‖ = ‖(y - x₁) + (x₁ - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x₁‖ + ‖x₁ - x₀‖ := norm_add_le _ _
        _ < (r₀ - ‖x₁ - x₀‖) + ‖x₁ - x₀‖ := by
            gcongr; simpa [Metric.mem_ball, dist_eq_norm] using hy
        _ = r₀ := sub_add_cancel _ _)
    have hmin_y := hΦ_min (boolPiLpPair y x₂)
    have hv_eq : boolPiLpPair x₁ x₂ = v := by
      ext b; cases b <;> simp [boolPiLpPair, x₁, x₂]
    have hx₂_memB : x₂ ∈ B := Metric.ball_subset_closedBall hx₂_B
    have hx₁_memB : x₁ ∈ B := Metric.ball_subset_closedBall hx₁_B
    have hLHS : Φ v + (Δ v : EReal) = ((f₀ x₁ : EReal) + (g₁ x₁ : EReal)) + φ x₂ := by
      dsimp [Φ, g₁]
      rw [← hv_eq, boolPiLpPair_ofLp_false, boolPiLpPair_ofLp_true,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero]
      have hx₂_bot := hφ_bot x₂
      generalize φ x₂ = zx2 at hx₂_bot ⊢
      induction zx2 with
      | bot => exact False.elim (hx₂_bot rfl)
      | top =>
        rw [EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _),
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.add_top_of_ne_bot (by
            rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_bot _)]
      | coe s =>
        simp only [← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    have hRHS : Φ (boolPiLpPair y x₂) + (Δ (boolPiLpPair y x₂) : EReal) =
        ((f₀ y : EReal) + (g₁ y : EReal)) + φ x₂ := by
      dsimp [Φ, g₁]
      rw [boolPiLpPair_ofLp_false, boolPiLpPair_ofLp_true,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_B),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero]
      have hx₂_bot := hφ_bot x₂
      generalize φ x₂ = zx2 at hx₂_bot ⊢
      induction zx2 with
      | bot => exact False.elim (hx₂_bot rfl)
      | top =>
        rw [EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _),
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.add_top_of_ne_bot (by
            rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_bot _)]
      | coe s =>
        simp only [← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    rw [hLHS, hRHS] at hmin_y
    have hΦ_v_ne_top : Φ v ≠ ⊤ := ne_top_of_le_ne_top hΦ_fin hΦ_v_le
    have hφ_x₂_top : φ x₂ ≠ ⊤ := by
      intro htop
      apply hΦ_v_ne_top
      dsimp [Φ]
      change ((f₀ x₁ : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₁) +
          ((φ x₂ + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₂) +
            ((k / 2 * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal)) = ⊤
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero, htop,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
    rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_y
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  have hΦ_v_ne_top : Φ v ≠ ⊤ := ne_top_of_le_ne_top hΦ_fin hΦ_v_le
  have hx₁_memB : x₁ ∈ B := Metric.ball_subset_closedBall hx₁_B
  have hx₂_memB : x₂ ∈ B := Metric.ball_subset_closedBall hx₂_B
  have hφ_x₂_top : φ x₂ ≠ ⊤ := by
    intro htop
    apply hΦ_v_ne_top
    dsimp [Φ]
    change ((f₀ x₁ : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₁) +
        ((φ x₂ + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₂) +
          ((k / 2 * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal)) = ⊤
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero, htop,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
  let g₂ : H → ℝ := fun y ↦ (k / 2) * ‖x₁ - y‖ ^ 2 + Δ (boolPiLpPair x₁ y)
  have hg₂_deriv : HasFDerivAt g₂
      (-(k • innerSL ℝ (x₁ - x₂)) + Δ'.comp (boolPiLpInr H)) x₂ := by
    have hsub : HasFDerivAt (fun y : H ↦ x₁ - y) (-(ContinuousLinearMap.id ℝ H)) x₂ :=
      (hasFDerivAt_id x₂).const_sub x₁
    have hsq := (hasStrictFDerivAt_norm_sq (x₁ - x₂)).hasFDerivAt.comp x₂ hsub
    have hq : HasFDerivAt (fun y : H ↦ (k / 2) * ‖x₁ - y‖ ^ 2)
        (-(k • innerSL ℝ (x₁ - x₂))) x₂ := by
      have hm := (hasFDerivAt_const (k / 2) x₂).mul hsq
      refine hm.congr_fderiv (by ext w; simp; ring)
    have hΔ2 : HasFDerivAt (fun y : H ↦ Δ (boolPiLpPair x₁ y))
        (Δ'.comp (boolPiLpInr H)) x₂ := by
      have hpair : (fun y : H ↦ Δ (boolPiLpPair x₁ y)) =
          fun y ↦ Δ (boolPiLpPair x₁ 0 + boolPiLpInr H y) :=
        funext fun y ↦ congrArg Δ (boolPiLpPair_eq_add_inr x₁ y)
      rw [hpair]
      have hr : HasFDerivAt (fun y : H ↦ boolPiLpPair x₁ 0 + boolPiLpInr H y)
          (boolPiLpInr H) x₂ := (boolPiLpInr H).hasFDerivAt.const_add _
      have hv_eq : boolPiLpPair x₁ 0 + boolPiLpInr H x₂ = v := by
        rw [← boolPiLpPair_eq_add_inr x₁ x₂]
        ext b; cases b <;> simp [boolPiLpPair, x₁, x₂]
      exact (hv_eq ▸ hΔ_diff).comp x₂ hr
    exact hq.add hΔ2
  have hlocal_min₂ : IsLocalMin (fun y : H ↦ φ y + (g₂ y : EReal)) x₂ := by
    have hr2_sub_pos : 0 < r₀ - ‖x₂ - x₀‖ :=
      sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hx₂_B)
    filter_upwards [Metric.ball_mem_nhds x₂ hr2_sub_pos] with y hy
    have hy_B : y ∈ B := by
      dsimp [B]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_of_lt (calc ‖y - x₀‖ = ‖(y - x₂) + (x₂ - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x₂‖ + ‖x₂ - x₀‖ := norm_add_le _ _
        _ < (r₀ - ‖x₂ - x₀‖) + ‖x₂ - x₀‖ := by
            gcongr; simpa [Metric.mem_ball, dist_eq_norm] using hy
        _ = r₀ := sub_add_cancel _ _)
    have hmin_y := hΦ_min (boolPiLpPair x₁ y)
    have hv_eq : boolPiLpPair x₁ x₂ = v := by
      ext b; cases b <;> simp [boolPiLpPair, x₁, x₂]
    have hLHS : Φ v + (Δ v : EReal) = (f₀ x₁ : EReal) + (φ x₂ + (g₂ x₂ : EReal)) := by
      dsimp [Φ, g₂]
      rw [← hv_eq, boolPiLpPair_ofLp_false, boolPiLpPair_ofLp_true,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero,
        ← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂)]
      simp only [← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
    have hRHS : Φ (boolPiLpPair x₁ y) + (Δ (boolPiLpPair x₁ y) : EReal) =
        (f₀ x₁ : EReal) + (φ y + (g₂ y : EReal)) := by
      dsimp [Φ, g₂]
      rw [boolPiLpPair_ofLp_false, boolPiLpPair_ofLp_true,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_B), add_zero, add_zero]
      have hy_bot := hφ_bot y
      generalize φ y = wy at hy_bot ⊢
      induction wy with
      | bot => exact False.elim (hy_bot rfl)
      | top =>
        rw [EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _),
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (by
            rw [← EReal.coe_mul, ← EReal.coe_add]
            exact EReal.coe_ne_bot _),
          EReal.coe_add_top]
      | coe s =>
        simp only [← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    rw [hLHS, hRHS] at hmin_y
    have hy_bot : φ y ≠ ⊥ := hφ_bot y
    generalize φ y = wy at hy_bot hmin_y ⊢
    induction wy with
    | bot => exact False.elim (hy_bot rfl)
    | top => simp
    | coe s =>
      rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_y
      rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
  have hζ₁ : -(k • innerSL ℝ (x₁ - x₂) + Δ'.comp (boolPiLpInl H)) ∈
      frechetSubdiff (fun y : H ↦ (f₀ y : EReal)) x₁ := by
    have hbot1 : (fun y : H ↦ (f₀ y : EReal) + (g₁ y : EReal)) x₁ ≠ ⊥ := by
      dsimp; rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
    have htop1 : (fun y : H ↦ (f₀ y : EReal) + (g₁ y : EReal)) x₁ ≠ ⊤ := by
      dsimp; rw [← EReal.coe_add]; exact EReal.coe_ne_top _
    have hz := zero_mem_frechetSubdiff_of_isLocalMin
      (f := fun y : H ↦ (f₀ y : EReal) + (g₁ y : EReal)) hbot1 htop1 hlocal_min₁
    rwa [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg₁_deriv, zero_sub] at hz
  let ξ₁ : StrongDual ℝ H := -(k • innerSL ℝ (x₁ - x₂) + Δ'.comp (boolPiLpInl H)) + ξ
  have hξ₁ : ξ₁ ∈ frechetSubdiff (fun y : H ↦ (f y : EReal)) x₁ := by
    have hf_eq : (fun y : H ↦ (f y : EReal)) =
        fun y ↦ (f₀ y : EReal) + ((ξ (y - x₀) : ℝ) : EReal) := by
      ext y
      dsimp [f₀]
      rw [← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring
    have hder : HasFDerivAt (fun y ↦ ξ (y - x₀)) ξ x₁ :=
      (ξ.hasFDerivAt.comp x₁ ((hasFDerivAt_id x₁).sub_const x₀)).congr_fderiv
        (ContinuousLinearMap.comp_id ξ)
    rw [hf_eq, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hder]
    simpa [ξ₁, add_sub_cancel_right] using hζ₁
  let ξ₂ : StrongDual ℝ H := k • innerSL ℝ (x₁ - x₂) - Δ'.comp (boolPiLpInr H)
  have hξ₂ : ξ₂ ∈ frechetSubdiff φ x₂ := by
    have hbot2 : (fun y : H ↦ φ y + (g₂ y : EReal)) x₂ ≠ ⊥ := by
      dsimp; rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    have htop2 : (fun y : H ↦ φ y + (g₂ y : EReal)) x₂ ≠ ⊤ := by
      dsimp; rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    have hz := zero_mem_frechetSubdiff_of_isLocalMin (f := fun y : H ↦ φ y + (g₂ y : EReal))
      hbot2 htop2 hlocal_min₂
    rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg₂_deriv] at hz
    convert hz using 1
    ext w; simp [ξ₂]; ring
  have hf_x₁_bd : |f x₁ - f x₀| < ε := by
    have hf0_bd : |f₀ x₁ - f₀ x₀| ≤ L * ‖x₁ - x₀‖ :=
      hf₀_lip x₁ (hB_sub_lip hx₁_memB) x₀ (hB_sub_lip hx₀_B)
    have hnorm1 : ‖x₁ - x₀‖ ≤ r₀ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx₁_memB
    have hf_diff : f x₁ - f x₀ = (f₀ x₁ - f₀ x₀) + ξ (x₁ - x₀) := by
      dsimp [f₀]; simp; ring
    calc |f x₁ - f x₀| ≤ |f₀ x₁ - f₀ x₀| + |ξ (x₁ - x₀)| := by rw [hf_diff]; exact abs_add_le _ _
      _ ≤ L * ‖x₁ - x₀‖ + ‖ξ‖ * ‖x₁ - x₀‖ := add_le_add hf0_bd (ξ.le_opNorm _)
      _ ≤ L * r₀ + L * r₀ := by
          have hξL : ‖ξ‖ ≤ L := by dsimp [L]; linarith [hK_nn]
          exact add_le_add (mul_le_mul_of_nonneg_left hnorm1 hL_pos.le)
            (mul_le_mul hξL hnorm1 (norm_nonneg _) hL_pos.le)
      _ ≤ ε / 4 + ε / 4 := add_le_add hr₀_Lε4 hr₀_Lε4
      _ < ε := by linarith
  have hφ_x₂_bd : |(φ x₂).toReal - (φ x₀).toReal| < ε := by
    have hlow : (φ x₀).toReal - ε / 4 < (φ x₂).toReal := by
      have hr2 := hr₂_sub (hB_sub_r₂ hx₂_memB)
      change (((φ x₀).toReal - ε / 4 : ℝ) : EReal) < φ x₂ at hr2
      rwa [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂), EReal.coe_lt_coe_iff] at hr2
    have hhigh : (φ x₂).toReal - (φ x₀).toReal ≤ ε / 4 := by
      have hle := hΦ_v_le
      have hΦv_eq : Φ v = ((f₀ x₁ + (φ x₂).toReal + k / 2 * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal) := by
        dsimp [Φ]
        change ((f₀ x₁ : EReal) + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₁) +
            ((φ x₂ + Bᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₂) +
              ((k / 2 * ‖x₁ - x₂‖ ^ 2 : ℝ) : EReal)) = _
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_memB),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₂_memB), add_zero, add_zero]
        conv_lhs => rw [← EReal.coe_toReal hφ_x₂_top (hφ_bot x₂)]
        simp only [← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
      have hΦz0_eq : Φ z₀ = ((f₀ x₀ + (φ x₀).toReal : ℝ) : EReal) := by
        conv_lhs => rw [hΦ_z₀, ← EReal.coe_toReal hφ_x₀_top hφ_x₀_bot, ← EReal.coe_add]
      rw [hΦv_eq, hΦz0_eq, EReal.coe_le_coe_iff] at hle
      have hk_sq : 0 ≤ k / 2 * ‖x₁ - x₂‖ ^ 2 := by positivity
      have hnorm1 : ‖x₁ - x₀‖ ≤ r₀ := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx₁_memB
      have hlip01 : f₀ x₀ - f₀ x₁ ≤ L * r₀ := by
        have h := (abs_le.mp (hf₀_lip x₀ (hB_sub_lip hx₀_B) x₁ (hB_sub_lip hx₁_memB))).2
        exact h.trans (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hnorm1) hL_pos.le)
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdual_bd : ‖ξ - (ξ₁ + ξ₂)‖ < ε := by
    have heq : ξ - (ξ₁ + ξ₂) = Δ'.comp (boolPiLpInl H) + Δ'.comp (boolPiLpInr H) := by
      ext w; simp [ξ₁, ξ₂]; ring
    rw [heq]
    have h1 : ‖Δ'.comp (boolPiLpInl H)‖ ≤ ‖Δ'‖ := by
      calc ‖Δ'.comp (boolPiLpInl H)‖ ≤ ‖Δ'‖ * ‖boolPiLpInl H‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Δ'‖ * 1 := mul_le_mul_of_nonneg_left (norm_boolPiLpInl_le H) (norm_nonneg _)
        _ = ‖Δ'‖ := mul_one _
    have h2 : ‖Δ'.comp (boolPiLpInr H)‖ ≤ ‖Δ'‖ := by
      calc ‖Δ'.comp (boolPiLpInr H)‖ ≤ ‖Δ'‖ * ‖boolPiLpInr H‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Δ'‖ * 1 := mul_le_mul_of_nonneg_left (norm_boolPiLpInr_le H) (norm_nonneg _)
        _ = ‖Δ'‖ := mul_one _
    have hΔ_num : 11 * ε_BP / δ_BP = (22 / 50 : ℝ) * ε := by
      dsimp [ε_BP, δ_BP]
      field_simp [hr₀_pos.ne']
      ring
    calc ‖Δ'.comp (boolPiLpInl H) + Δ'.comp (boolPiLpInr H)‖
        ≤ ‖Δ'.comp (boolPiLpInl H)‖ + ‖Δ'.comp (boolPiLpInr H)‖ := norm_add_le _ _
      _ ≤ ‖Δ'‖ + ‖Δ'‖ := add_le_add h1 h2
      _ ≤ 11 * ε_BP / δ_BP + 11 * ε_BP / δ_BP := add_le_add hΔ'_norm hΔ'_norm
      _ = (44 / 50 : ℝ) * ε := by rw [hΔ_num]; ring
      _ < ε := by linarith
  exact ⟨x₁, x₂, ξ₁, hξ₁, ξ₂, hξ₂, hx₁_ε, hx₂_ε, hf_x₁_bd, hφ_x₂_bd, hdual_bd⟩


end FuzzyFrechetSum

end OptimizationDynamics.VariationalAnalysis
