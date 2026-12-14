/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Inertial
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# The Nesterov mesh limit at a regular solution

Positive extrapolation weights are bounded by one, so stability of the
discrete phase scheme is uniform near the singular initial time. The
local mismatch in damping contributes a summable mesh error budget.
-/

public section

open Set

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : H → H} {L K : NNReal} {h T M : ℝ} {x v A : ℝ → H}

private theorem nesterovPhaseStep_stability (hL : LipschitzWith L F) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (k : ℕ) (p q : H × H) :
    ‖nesterovPhaseStep F h k p - nesterovPhaseStep F h k q‖ ≤
      (1 + h * (1 + 4 * (L : ℝ))) * ‖p - q‖ := by
  let b := nesterovMomentum k
  let Y (z : H × H) := z.1 + (h * b) • z.2
  let V (z : H × H) := b • z.2 - h • F (Y z)
  have hb : 0 ≤ b := nesterovMomentum_nonneg k
  have hb1 : b ≤ 1 := nesterovMomentum_le_one k
  have hp : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hq : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  have hY : ‖Y p - Y q‖ ≤ 2 * ‖p - q‖ := by
    rw [show Y p - Y q = (p.1 - q.1) + (h * b) • (p.2 - q.2) by dsimp only [Y]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hh hb)]
    have hhb : h * b ≤ 1 := (mul_le_of_le_one_left hb hh1).trans hb1
    linarith only [hp, (mul_le_mul_of_nonneg_left hq (mul_nonneg hh hb)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hhb)]
  have hF := hL.dist_le_mul (Y p) (Y q)
  simp only [dist_eq_norm] at hF
  have hV : ‖V p - V q‖ ≤ (1 + 2 * (L : ℝ) * h) * ‖p - q‖ := by
    rw [show V p - V q = b • (p.2 - q.2) - h • (F (Y p) - F (Y q)) by dsimp only [V]; module]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul b, norm_smul h, Real.norm_of_nonneg hb, Real.norm_of_nonneg hh]
    linarith only [(mul_le_mul_of_nonneg_left hq hb).trans
      (mul_le_of_le_one_left (norm_nonneg _) hb1), mul_le_mul_of_nonneg_left
        (hF.trans (mul_le_mul_of_nonneg_left hY L.coe_nonneg)) hh]
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖p.1 + h • V p - (q.1 + h • V q)‖ ≤ _
    rw [show p.1 + h • V p - (q.1 + h • V q) = (p.1 - q.1) + h • (V p - V q) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh]
    nlinarith only [hp, mul_le_mul_of_nonneg_left hV hh,
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hh1) hh) L.coe_nonneg)
        (norm_nonneg (p - q)),
      mul_nonneg (mul_nonneg hh L.coe_nonneg) (norm_nonneg (p - q))]
  · exact hV.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hh L.coe_nonneg, hh]) (norm_nonneg _))

private theorem norm_time_remainder_le {u D : ℝ → H} {a b C : ℝ} {d : H}
    (hab : a ≤ b) (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (D t) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, ‖D t - d‖ ≤ C) :
    ‖u b - u a - (b - a) • d‖ ≤ C * (b - a) := by
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ u s - s • d) (D t - d) (Icc a b) t := by
    have hlin := ((hasDerivAt_id' t).smul_const d).hasDerivWithinAt (s := Icc a b)
    change HasDerivWithinAt (u - fun y ↦ y • d) (D t - d) (Icc a b) t
    simpa only [one_smul, id_eq] using (hu t ht).sub hlin
  have hl := norm_image_sub_le_of_norm_deriv_le_segment' hder
    (fun t ht ↦ hD t ⟨ht.1, ht.2.le⟩) b ⟨hab, le_rfl⟩
  convert hl using 2
  module

private theorem nesterovPhaseStep_mesh_error
    (hL : LipschitzWith L F) (hK : LipschitzOnWith K A (Icc 0 T)) (hM : 0 ≤ M)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (A t) (Icc 0 T) t)
    (hv₀ : v 0 = 0) (hA : ∀ t ∈ Ioc 0 T, A t = -((3 / t) • v t) - F (x t))
    (hbound : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) (hh : 0 < h) (hh1 : h ≤ 1)
    (k : ℕ) (ht : ((k : ℝ) + 1) * h ≤ T) :
    let a := (k : ℝ) * h
    let b := a + h
    ‖nesterovPhaseStep F h k (x a, v a) - (x b, v b)‖ ≤
      ((K : ℝ) + M * (1 + (L : ℝ) * T)) * h ^ 2 +
        (6 * M + 2 * ‖F (x 0)‖) * h / ((k : ℝ) + 2) := by
  let a := (k : ℝ) * h
  let b := a + h
  let β := nesterovMomentum k
  let Y := x a + (h * β) • v a
  let V := β • v a - h • F Y
  let C := (K : ℝ) + M * (L : ℝ) * T
  let D := 6 * M + 2 * ‖F (x 0)‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hab : a ≤ b := le_add_of_nonneg_right hh.le
  have hbT : b ≤ T := by dsimp only [b, a]; linarith only [ht]
  have hT : 0 ≤ T := ha.trans (hab.trans hbT)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hbT
  have hvL {s t : ℝ} (hs : s ∈ Icc 0 T) (ht' : t ∈ Icc 0 T) :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hv hbound (convex_Icc 0 T) hs ht'
  have hvA : ‖v a‖ ≤ M * a := by
    simpa only [hv₀, sub_zero, Real.norm_of_nonneg ha] using hvL ⟨le_rfl, hT⟩ ⟨ha, hab.trans hbT⟩
  have hvB : ‖v b - v a - h • A a‖ ≤ (K : ℝ) * h ^ 2 := by
    have hc (s : ℝ) (hs : s ∈ Icc a b) : ‖A s - A a‖ ≤ (K : ℝ) * h := by
      have hd := lipschitzOnWith_iff_dist_le_mul.mp hK s (hsub hs) a (hsub ⟨le_rfl, hab⟩)
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (by dsimp only [b] at hs; linarith [hs.2])
        K.coe_nonneg)
    have hr := norm_time_remainder_le hab (fun t ht ↦ (hv t (hsub ht)).mono hsub) hc
    rw [show b - a = h by dsimp only [b]; ring] at hr
    linarith only [hr]
  have hxB : ‖x b - x a - h • v b‖ ≤ M * h ^ 2 := by
    have hc (s : ℝ) (hs : s ∈ Icc a b) : ‖v s - v b‖ ≤ M * h := by
      have hh' := hvL (hsub ⟨hab, le_rfl⟩) (hsub hs)
      rw [← neg_sub b s, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_left (by dsimp only [b]; linarith [hs.1]) hM)
    have hr := norm_time_remainder_le hab (fun t ht ↦ (hx t (hsub ht)).mono hsub) hc
    rw [show b - a = h by dsimp only [b]; ring] at hr
    linarith only [hr]
  have hV : ‖V - v b‖ ≤ C * h ^ 2 + D * h / ((k : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hβ : β = 0 := by norm_num [β, nesterovMomentum]
      have ha0 : a = 0 := by simp [a]
      have hb0 : b = h := by simp [b, ha0]
      have hvb : ‖v b‖ ≤ M * h := by
        simpa only [hb0, hv₀, sub_zero, Real.norm_of_nonneg hh.le] using
          hvL ⟨le_rfl, hT⟩ (hsub ⟨hab, le_rfl⟩)
      have hterm : V = -(h • F (x 0)) := by simp [V, Y, hβ, ha0]
      rw [hterm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hh.le]
      simp only [Nat.cast_zero, zero_add, D]
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      nlinarith only [hvb, mul_nonneg hM hh.le, mul_nonneg hC (sq_nonneg h)]
    · have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
      have hka : 0 < a := mul_pos hk' hh
      have hb₂ : 0 < (k : ℝ) + 2 := by positivity
      have hβ : β = 1 - 3 / ((k : ℝ) + 2) := by
        have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
        rw [show β = max 0 (((k : ℝ) - 1) / ((k : ℝ) + 2)) from rfl,
          max_eq_right (div_nonneg (sub_nonneg.mpr h1) hb₂.le)]
        field_simp
        ring
      have hcoeff : β - 1 + h * (3 / a) = 6 / ((k : ℝ) * ((k : ℝ) + 2)) := by
        rw [hβ]
        dsimp only [a]
        field_simp [hk'.ne', hh.ne', hb₂.ne']
        ring
      have hdiff : V - v a - h • A a =
          (6 / ((k : ℝ) * ((k : ℝ) + 2))) • v a - h • (F Y - F (x a)) := by
        rw [hA a ⟨hka, hab.trans hbT⟩, ← hcoeff]
        dsimp only [V]
        module
      have hfY := hL.dist_le_mul Y (x a)
      rw [dist_eq_norm, dist_eq_norm, show Y - x a = (h * β) • v a by dsimp only [Y]; abel,
        norm_smul, Real.norm_of_nonneg (mul_nonneg hh.le (nesterovMomentum_nonneg k))] at hfY
      have hhb : h * β ≤ h := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (nesterovMomentum_le_one k) hh.le
      have hfYa : ‖F Y - F (x a)‖ ≤ (L : ℝ) * h * (M * T) := by
        apply hfY.trans
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul hhb
          (hvA.trans (mul_le_mul_of_nonneg_left (hab.trans hbT) hM)) (norm_nonneg _)
          hh.le) L.coe_nonneg
      have hvel : ‖V - v a - h • A a‖ ≤
          (L : ℝ) * M * T * h ^ 2 + 6 * M * h / ((k : ℝ) + 2) := by
        rw [hdiff]
        refine (norm_sub_le _ _).trans ?_
        have hscale : 0 ≤ 6 / ((k : ℝ) * (k + 2)) := by positivity
        rw [norm_smul (6 / _ : ℝ), Real.norm_of_nonneg hscale,
          norm_smul h, Real.norm_of_nonneg hh.le]
        have hz : (6 / ((k : ℝ) * ((k : ℝ) + 2))) * (M * a) = 6 * M * h / ((k : ℝ) + 2) := by
          dsimp only [a]
          field_simp [hk'.ne', hb₂.ne']
        linarith only [mul_le_mul_of_nonneg_left hvA (by positivity : 0 ≤ 6 / ((k : ℝ) * (k + 2))),
          mul_le_mul_of_nonneg_left hfYa hh.le, hz]
      rw [show V - v b = (V - v a - h • A a) - (v b - v a - h • A a) by abel]
      refine (norm_sub_le _ _).trans ?_
      have heq : D * h = 6 * M * h + 2 * ‖F (x 0)‖ * h := by dsimp only [D]; ring
      rw [heq, add_div]
      dsimp only [C]
      linarith only [hvel, hvB, div_nonneg (mul_nonneg
        (mul_nonneg zero_le_two (norm_nonneg (F (x 0)))) hh.le) hb₂.le]
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖x a + h • V - x b‖ ≤ _
    rw [show x a + h • V - x b = h • (V - v b) - (x b - x a - h • v b) by module]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    have h := mul_le_of_le_one_left (norm_nonneg (V - v b)) hh1
    dsimp only [C, D] at hV
    linarith only [h, hV, hxB]
  · exact hV.trans (by dsimp only [C, D]; nlinarith only [mul_nonneg hM (sq_nonneg h)])

private theorem inv_natCast_add_two_le_sqrt_sub (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) := by
  let a := Real.sqrt (k : ℝ)
  let b := Real.sqrt ((k : ℝ) + 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < (k : ℝ) + 2 := by positivity
  have hdiff : (b - a) * (b + a) = 1 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
      Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity)]
  have hba : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hbk : b ≤ (k : ℝ) + 2 := by
    nlinarith only [sq_nonneg (b - 1), Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity)]
  calc
    _ ≤ 2 / (b + a) := by
      apply (div_le_div_iff₀ hpos (add_pos_of_pos_of_nonneg hb ha)).mpr
      linarith only [hba, hbk]
    _ = _ := by
      apply (div_eq_iff (add_pos_of_pos_of_nonneg hb ha).ne').mpr
      change 2 = 2 * (b - a) * (b + a)
      rw [mul_assoc, hdiff, mul_one]

/-- Nesterov's iterates at step `h²` track the solution with damping `3/t`
on the grid `t = n h`, uniformly on bounded time intervals.
This differs from [su2016], Theorem 2, by imposing a Lipschitz acceleration on the
supplied solution and giving an explicit phase-space error including the
finite-difference velocities. The error is `O(√h)` uniformly for `n h ≤ T`. -/
@[main_result, cite su2016 "Theorem 2, continuous-time limit of Nesterov's method"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := acceleratedGradient)
    (mode := flowTracking) (rate := "Uniform grid error O(√h) as h → 0")]
theorem nesterovPhase_mesh_error_le
    (hL : LipschitzWith L F) (hK : LipschitzOnWith K A (Icc 0 T)) (hM : 0 ≤ M)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (A t) (Icc 0 T) t)
    (hv₀ : v 0 = 0) (hA : ∀ t ∈ Ioc 0 T, A t = -((3 / t) • v t) - F (x t))
    (hbound : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) (hh : 0 < h) (hh1 : h ≤ 1)
    (n : ℕ) (hn : (n : ℝ) * h ≤ T) :
    ‖nesterovPhase F h (x 0) n - (x ((n : ℝ) * h), v ((n : ℝ) * h))‖ ≤
      Real.exp ((1 + 4 * (L : ℝ)) * T) *
        (((K : ℝ) + M * (1 + (L : ℝ) * T)) * T * h +
          (12 * M + 4 * ‖F (x 0)‖) * Real.sqrt (T * h)) := by
  let P (k : ℕ) := (x ((k : ℝ) * h), v ((k : ℝ) * h))
  let e (k : ℕ) := ‖nesterovPhase F h (x 0) k - P k‖
  let c := 1 + 4 * (L : ℝ)
  let q := 1 + h * c
  let C := (K : ℝ) + M * (1 + (L : ℝ) * T)
  let D := 6 * M + 2 * ‖F (x 0)‖
  have hT : 0 ≤ T := (by positivity : 0 ≤ (n : ℝ) * h).trans hn
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hq : 1 ≤ q := le_add_of_nonneg_right (by dsimp only [c]; positivity)
  have hstep (i : ℕ) (hi : ((i : ℝ) + 1) * h ≤ T) :
      e (i + 1) ≤ q * e i + C * h ^ 2 + D * h / ((i : ℝ) + 2) := by
    have hloc := nesterovPhaseStep_mesh_error hL hK hM hx hv hv₀ hA hbound hh hh1 i hi
    have hs := nesterovPhaseStep_stability hL hh.le hh1 i (nesterovPhase F h (x 0) i) (P i)
    rw [← dist_eq_norm] at hs
    dsimp only at hloc
    rw [← dist_eq_norm] at hloc
    have hgrid : ((i : ℝ) + 1) * h = (i : ℝ) * h + h := by ring
    change dist (nesterovPhaseStep F h i (P i))
      (x ((i : ℝ) * h + h), v ((i : ℝ) * h + h)) ≤ _ at hloc
    rw [← hgrid, ← Nat.cast_succ] at hloc
    change ‖nesterovPhaseStep F h i (nesterovPhase F h (x 0) i) - P (i + 1)‖ ≤ _
    rw [← dist_eq_norm]
    linarith only [dist_triangle (nesterovPhaseStep F h i (nesterovPhase F h (x 0) i))
      (nesterovPhaseStep F h i (P i)) (P (i + 1)), hs, hloc]
  let S (i : ℕ) := (i : ℝ) * (C * h ^ 2) + 2 * D * h * Real.sqrt i
  have hS (i : ℕ) : C * h ^ 2 + D * h / ((i : ℝ) + 2) ≤ S (i + 1) - S i := by
    have ht := mul_le_mul_of_nonneg_left (inv_natCast_add_two_le_sqrt_sub i)
      (show 0 ≤ D * h by positivity)
    dsimp only [S]
    rw [Nat.cast_succ]
    rw [← mul_div_assoc, mul_one] at ht
    linarith only [ht]
  have hglobal (i : ℕ) (hi : (i : ℝ) * h ≤ T) : e i ≤ q ^ i * S i := by
    induction i with
    | zero => simp [e, P, hv₀, S]
    | succ i ih =>
      have hip : (i : ℝ) * h ≤ T := by rw [Nat.cast_succ] at hi; linarith only [hi, hh]
      have hs := hstep i (by rwa [← Nat.cast_succ])
      have hqP : 1 ≤ q ^ (i + 1) := one_le_pow₀ hq
      have hb : 0 ≤ C * h ^ 2 + D * h / ((i : ℝ) + 2) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (ih hip) (zero_le_one.trans hq)
      have h2 := mul_le_mul_of_nonneg_left (hS i) (zero_le_one.trans hqP)
      have h3 := le_mul_of_one_le_left hb hqP
      rw [pow_succ' q i] at h2 h3 ⊢
      linarith only [hs, h1, h2, h3]
  have hexp : q ^ n ≤ Real.exp (c * T) := by
    have hqE : q ≤ Real.exp (h * c) := by
      change 1 + h * c ≤ Real.exp (h * c)
      rw [add_comm]
      exact Real.add_one_le_exp (h * c)
    calc
      _ ≤ Real.exp (h * c) ^ n := pow_le_pow_left₀ (zero_le_one.trans hq) hqE _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        dsimp only [c]
        nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ c by dsimp only [c]; positivity)]
  have hs : h * Real.sqrt n ≤ Real.sqrt (T * h) := by
    rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (mul_nonneg hT hh.le)]
    nlinarith only [mul_le_mul_of_nonneg_right hn hh.le]
  have hSE : S n ≤ C * T * h + 2 * D * Real.sqrt (T * h) := by
    dsimp only [S]
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ C * h by positivity),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * D by positivity)]
  apply (hglobal n hn).trans
  have h' := mul_le_mul hexp hSE (show 0 ≤ S n by dsimp only [S]; positivity) (Real.exp_pos _).le
  dsimp only [c, C, D] at h'
  linarith only [h']

end OptimizationDynamics
