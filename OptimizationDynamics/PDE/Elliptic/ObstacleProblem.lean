/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev
public import OptimizationDynamics.VI.StrongMonotone
import OptimizationDynamics.Meta.Provenance

/-!
# Elliptic Obstacle Problem and Lions–Stampacchia Variational Inequalities

This module develops abstract Hilbert-space Lions–Stampacchia variational inequalities and the
concrete multidimensional elliptic obstacle problem on `BoxH1Zero a b` ([kinderlehrer2000]):

1. **Abstract Lions–Stampacchia theorem** ([kinderlehrer2000], Ch. II, Thm. 2.1):
   For a bounded coercive bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` on a complete real Hilbert space
   `V`, a nonempty closed convex constraint set `K ⊆ V`, and a dual load `ℓ : StrongDual ℝ V`,
   there exists a unique `u ∈ K` solving `∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)`, with sharp
   load stability `‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / c`. When `a` is symmetric, this VI is equivalent to
   minimizing the quadratic energy `J(v) = (1/2) a v v - ℓ v` over `K`.
2. **Concrete multidimensional elliptic obstacle problem** on `BoxH1Zero a b`
   ([kinderlehrer2000], Ch. II, §5–6):
   - `obstacleSet a b ψ := {u : BoxH1Zero a b | ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b u}` is convex
     and closed in `H¹₀(Ω)` (proved via the 1-Lipschitz positive-part distance
     `f ↦ ‖(ψ - f)⁺‖_{L²}`).
   - `box_obstacle_existsUnique` and `box_obstacle_load_stability`.
   - `box_obstacle_supersolution_sign`: distributional complementarity inequality
     `∀ φ, 0 ≤ᵐ h1ZeroVal φ → ℓ φ ≤ a_D u φ` (`-div(κ ∇u) + c₀ u - ℓ ≥ 0` in `H⁻¹(Ω)`).
   - `box_obstacle_coincidence_eq`: exact weak PDE `a_D u φ = ℓ φ` on test functions supported
     in the non-contact set (`|φ| ≤ u - ψ` a.e.).
   - `box_obstacle_comparison`: weak monotonicity `ψ₁ ≤ᵐ ψ₂ ∧ f₁ ≤ᵐ f₂ ⟹ u₁ ≤ᵐ u₂` under
     the Stampacchia positive-part truncation property for `(u₁ - u₂)⁺`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamics.PDE.Elliptic

section AbstractLionsStampacchia

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Lions–Stampacchia theorem** ([kinderlehrer2000], Chapter II, Theorem 2.1).
For a bounded coercive bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` on a complete real Hilbert space
`V`, a nonempty closed convex set `K ⊆ V`, and a dual load `ℓ : StrongDual ℝ V`, there exists a
unique `u ∈ K` satisfying the elliptic variational inequality
`∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)`. -/
@[main_result, cite kinderlehrer2000 "Chapter II, Theorem 2.1, Lions–Stampacchia theorem"]
theorem lions_stampacchia_existsUnique
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    {K : Set V} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (ℓ : StrongDual ℝ V) :
    ∃! u : V, u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ a u (v - u) := by
  obtain ⟨c, hc, hco⟩ := ha
  let F : V → StrongDual ℝ V := fun u ↦ a u - ℓ
  have hstrong : IsStronglyMonotoneOn c F K := by
    intro x _ y _
    have hsub : F x - F y = a (x - y) := by
      ext v
      simp [F, map_sub, sub_apply]
    rw [hsub]
    have h := hco (x - y)
    rwa [mul_assoc, ← sq] at h
  have hcont : Continuous F := a.continuous.sub continuous_const
  have hhemi : VI.IsHemicontinuousOn F K :=
    ContinuousOn.isHemicontinuousOn hK_conv hcont.continuousOn
  obtain ⟨u, hu, huniq⟩ :=
    VI.existsUnique_isVISolution_of_isStronglyMonotoneOn hK_conv hK_closed hK_ne hc hstrong hhemi
  have hiff : ∀ x : V, VI.IsVISolution F K x ↔ x ∈ K ∧ ∀ v ∈ K, ℓ (v - x) ≤ a x (v - x) := by
    intro x
    constructor
    · rintro ⟨hxK, hvi⟩
      refine ⟨hxK, fun v hv ↦ ?_⟩
      have h := hvi hv
      simp only [F, sub_apply] at h
      linarith
    · rintro ⟨hxK, hvi⟩
      refine ⟨hxK, fun v hv ↦ ?_⟩
      have h := hvi v hv
      simp only [F, sub_apply]
      linarith
  refine ⟨u, (hiff u).mp hu, fun y hy ↦ huniq y ((hiff y).mpr hy)⟩

omit [CompleteSpace V] in
/-- Sharp inverse-coercivity load stability for Lions–Stampacchia variational inequalities. -/
theorem lions_stampacchia_load_stability
    (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ a v v)
    {K : Set V} {ℓ₁ ℓ₂ : StrongDual ℝ V} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ K) (hvi₁ : ∀ v ∈ K, ℓ₁ (v - u₁) ≤ a u₁ (v - u₁))
    (hu₂ : u₂ ∈ K) (hvi₂ : ∀ v ∈ K, ℓ₂ (v - u₂) ≤ a u₂ (v - u₂)) :
    ‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / c := by
  have hstrong : IsStronglyMonotoneOn c (fun u : V ↦ a u) K := by
    intro x _ y _
    rw [← map_sub]
    have h := hco (x - y)
    rwa [mul_assoc, ← sq] at h
  have h1 : VI.IsVISolution (fun z ↦ a z - ℓ₁) K u₁ :=
    ⟨hu₁, fun v hv ↦ by simp only [sub_apply]; linarith [hvi₁ v hv]⟩
  have h2 : VI.IsVISolution (fun z ↦ a z - ℓ₂) K u₂ :=
    ⟨hu₂, fun v hv ↦ by simp only [sub_apply]; linarith [hvi₂ v hv]⟩
  have h := VI.IsVISolution.norm_sub_le_load_difference h1 h2 hc hstrong
  rwa [← div_eq_inv_mul] at h

omit [CompleteSpace V] in
/-- **Variational equivalence with quadratic energy minimization** ([kinderlehrer2000],
Chapter II, Theorem 2.1): when `a` is symmetric and coercive, `u ∈ K` solves the
Lions–Stampacchia VI if and only if `u` minimizes `J(v) = (1 / 2) * a v v - ℓ v` over `K`. -/
@[main_result, cite kinderlehrer2000 "Chapter II, Theorem 2.1 (symmetric energy equivalence)"]
theorem lions_stampacchia_iff_energy_min
    (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ x y : V, a x y = a y x)
    (hnn : ∀ v : V, 0 ≤ a v v)
    {K : Set V} (hK_conv : Convex ℝ K)
    (ℓ : StrongDual ℝ V) {u : V} (hu : u ∈ K) :
    (∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)) ↔
      ∀ v ∈ K, (1 / 2 : ℝ) * a u u - ℓ u ≤ (1 / 2 : ℝ) * a v v - ℓ v := by
  have hexpand : ∀ v : V,
      ((1 / 2 : ℝ) * a v v - ℓ v) - ((1 / 2 : ℝ) * a u u - ℓ u) =
        (a u (v - u) - ℓ (v - u)) + (1 / 2 : ℝ) * a (v - u) (v - u) := by
    intro v
    have hsplit : v = u + (v - u) := by abel
    have ha_exp : a v v = a u u + 2 * a u (v - u) + a (v - u) (v - u) := by
      conv_lhs => rw [hsplit]
      simp only [map_add, add_apply]
      linarith [hsymm (v - u) u]
    rw [ha_exp, map_sub ℓ v u]
    ring
  constructor
  · intro hvi v hv
    have h1 := hvi v hv
    have h2 := hnn (v - u)
    linarith [hexpand v]
  · intro hmin v hv
    by_contra hlt
    push Not at hlt
    let d := a u (v - u) - ℓ (v - u)
    have hd_neg : d < 0 := sub_neg.mpr hlt
    have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ t * d + (1 / 2 : ℝ) * t ^ 2 * a (v - u) (v - u) := by
      intro t ht0 ht1
      have hmem : u + t • (v - u) ∈ K := by
        have : u + t • (v - u) = (1 - t) • u + t • v := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [this]
        exact hK_conv hu hv (by linarith) ht0.le (by ring)
      have hm := hmin (u + t • (v - u)) hmem
      have he := hexpand (u + t • (v - u))
      have hsub : (u + t • (v - u)) - u = t • (v - u) := by abel
      rw [hsub] at he
      simp only [map_smul, smul_apply, smul_eq_mul] at he
      have hmul : (1 / 2 : ℝ) * (t * (t * a (v - u) (v - u))) =
          (1 / 2 : ℝ) * t ^ 2 * a (v - u) (v - u) := by ring
      dsimp only [d]
      linarith
    let M : ℝ := a (v - u) (v - u) + 1
    have hM_pos : 0 < M := by linarith [hnn (v - u)]
    let t₀ : ℝ := min 1 ((-d) / M)
    have ht0_pos : 0 < t₀ := lt_min one_pos (div_pos (neg_pos.mpr hd_neg) hM_pos)
    have ht0_le1 : t₀ ≤ 1 := min_le_left _ _
    have ht0_leM : t₀ ≤ (-d) / M := min_le_right _ _
    have hbad := hpos t₀ ht0_pos ht0_le1
    have hbound : t₀ * a (v - u) (v - u) ≤ -d := by
      calc t₀ * a (v - u) (v - u)
          ≤ t₀ * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) ht0_pos.le
        _ ≤ ((-d) / M) * M := mul_le_mul_of_nonneg_right ht0_leM hM_pos.le
        _ = -d := div_mul_cancel₀ (-d) hM_pos.ne'
    nlinarith [ht0_pos, hbound, hd_neg]

end AbstractLionsStampacchia

section BoxObstacle

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

/-- The admissible obstacle set `K_ψ = {u ∈ H¹₀(Ω) | ψ ≤ u a.e.}` in `BoxH1Zero a b`. -/
def obstacleSet (ψ : Lp ℝ 2 (boxMeasure a b)) : Set (BoxH1Zero a b) :=
  {u | ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b u}

/-- `obstacleSet a b ψ` is convex for every `L²(Ω)` obstacle `ψ`. -/
theorem convex_obstacleSet (ψ : Lp ℝ 2 (boxMeasure a b)) :
    Convex ℝ (obstacleSet a b ψ) := by
  intro u hu v hv s t hs ht hst
  change ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (s • u + t • v)
  rw [map_add, map_smul, map_smul]
  filter_upwards [hu, hv,
    Lp.coeFn_add (s • h1ZeroVal a b u) (t • h1ZeroVal a b v),
    Lp.coeFn_smul s (h1ZeroVal a b u),
    Lp.coeFn_smul t (h1ZeroVal a b v)] with x hux hvx hadd hsu htv
  rw [hadd, Pi.add_apply, hsu, htv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc ψ x = (s + t) * ψ x := by rw [hst, one_mul]
    _ = s * ψ x + t * ψ x := by ring
    _ ≤ s * h1ZeroVal a b u x + t * h1ZeroVal a b v x :=
        add_le_add (mul_le_mul_of_nonneg_left hux hs) (mul_le_mul_of_nonneg_left hvx ht)

private lemma memLp_posPart_sub (ψ f : Lp ℝ 2 (boxMeasure a b)) :
    MemLp (fun x ↦ max (ψ x - f x) 0) 2 (boxMeasure a b) := by
  have hg : MemLp (fun x ↦ |ψ x - f x|) 2 (boxMeasure a b) :=
    ((Lp.memLp ψ).sub (Lp.memLp f)).norm
  refine hg.mono'
    (((Lp.aestronglyMeasurable ψ).sub (Lp.aestronglyMeasurable f)).sup aestronglyMeasurable_const)
    ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- `obstacleSet a b ψ` is closed in `BoxH1Zero a b` for every `L²(Ω)` obstacle `ψ`,
proved via continuity of the positive-part defect `u ↦ ‖(ψ - u)⁺‖_{L²(Ω)}`. -/
theorem isClosed_obstacleSet (ψ : Lp ℝ 2 (boxMeasure a b)) :
    IsClosed (obstacleSet a b ψ) := by
  let defect : BoxH1Zero a b → ℝ := fun u ↦
    ‖(memLp_posPart_sub a b ψ (h1ZeroVal a b u)).toLp
      (fun x ↦ max (ψ x - h1ZeroVal a b u x) 0)‖
  have hzero_iff : ∀ u : BoxH1Zero a b, defect u = 0 ↔ u ∈ obstacleSet a b ψ := by
    intro u
    change ‖_‖ = 0 ↔ ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b u
    rw [norm_eq_zero, Lp.ext_iff]
    constructor
    · intro h
      filter_upwards [h, (memLp_posPart_sub a b ψ (h1ZeroVal a b u)).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hx hcoe hz
      rw [hcoe, hz, Pi.zero_apply] at hx
      have hle : ψ x - h1ZeroVal a b u x ≤ 0 := (max_eq_right_iff.mp hx)
      linarith
    · intro h
      filter_upwards [h, (memLp_posPart_sub a b ψ (h1ZeroVal a b u)).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hx hcoe hz
      rw [hcoe, hz, Pi.zero_apply]
      exact max_eq_right (sub_nonpos.mpr hx)
  have hlip : LipschitzWith 1 (fun u : BoxH1Zero a b ↦
      (memLp_posPart_sub a b ψ (h1ZeroVal a b u)).toLp
        (fun x ↦ max (ψ x - h1ZeroVal a b u x) 0)) := by
    -- First show `1`-Lipschitz in `h1ZeroVal`, then compose with `h1ZeroVal` (`‖·‖ ≤ 1`).
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hpt : ∀ᵐ x ∂boxMeasure a b,
        ‖((memLp_posPart_sub a b ψ (h1ZeroVal a b u)).toLp
            (fun y ↦ max (ψ y - h1ZeroVal a b u y) 0) -
          (memLp_posPart_sub a b ψ (h1ZeroVal a b v)).toLp
            (fun y ↦ max (ψ y - h1ZeroVal a b v y) 0)) x‖ ≤
        ‖(h1ZeroVal a b u - h1ZeroVal a b v) x‖ := by
      filter_upwards [
        Lp.coeFn_sub
          ((memLp_posPart_sub a b ψ (h1ZeroVal a b u)).toLp _)
          ((memLp_posPart_sub a b ψ (h1ZeroVal a b v)).toLp _),
        (memLp_posPart_sub a b ψ (h1ZeroVal a b u)).coeFn_toLp,
        (memLp_posPart_sub a b ψ (h1ZeroVal a b v)).coeFn_toLp,
        Lp.coeFn_sub (h1ZeroVal a b u) (h1ZeroVal a b v)] with x hsub hu hv huv
      rw [hsub, Pi.sub_apply, hu, hv, huv, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      have hmax_lip : ∀ s t : ℝ, |max s 0 - max t 0| ≤ |s - t| := by
        intro s t
        rw [abs_le]
        constructor <;> cases le_total s 0 <;> cases le_total t 0 <;>
          simp [*] <;> linarith [neg_abs_le (s - t), le_abs_self (s - t)]
      calc |max (ψ x - h1ZeroVal a b u x) 0 - max (ψ x - h1ZeroVal a b v x) 0|
          ≤ |(ψ x - h1ZeroVal a b u x) - (ψ x - h1ZeroVal a b v x)| := hmax_lip _ _
        _ = |h1ZeroVal a b v x - h1ZeroVal a b u x| := by ring_nf
        _ = |h1ZeroVal a b u x - h1ZeroVal a b v x| := abs_sub_comm _ _
    have hval_le : ‖(memLp_posPart_sub a b ψ (h1ZeroVal a b u)).toLp
          (fun y ↦ max (ψ y - h1ZeroVal a b u y) 0) -
        (memLp_posPart_sub a b ψ (h1ZeroVal a b v)).toLp
          (fun y ↦ max (ψ y - h1ZeroVal a b v y) 0)‖ ≤
        ‖h1ZeroVal a b u - h1ZeroVal a b v‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt)
    have hproj_le : ‖h1ZeroVal a b u - h1ZeroVal a b v‖ ≤ ‖u - v‖ := by
      rw [← map_sub]
      exact le_of_eq_of_le (by rfl) (by
        have hsq : ‖h1ZeroVal a b (u - v)‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
          have hn := norm_sq_sobolevAmbient a b (u - v).1
          have hnn : 0 ≤ ∑ i : Fin (n + 1), ‖sobolevGrad a b i (u - v).1‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          change ‖sobolevVal a b (u - v).1‖ ^ 2 ≤ ‖(u - v).1‖ ^ 2
          linarith
        nlinarith [norm_nonneg (h1ZeroVal a b (u - v)), norm_nonneg (u - v)])
    exact hval_le.trans hproj_le
  have hcont : Continuous defect := hlip.continuous.norm
  have heq : obstacleSet a b ψ = defect ⁻¹' {0} := by
    ext u; exact (hzero_iff u).symm
  rw [heq]
  exact isClosed_singleton.preimage hcont

/-- **Existence and uniqueness for the multidimensional elliptic obstacle problem on `H¹₀(Ω)`**
([kinderlehrer2000], Chapter II, §5). -/
@[main_result, cite kinderlehrer2000 "Chapter II, Section 5, Elliptic obstacle problem in H¹₀(Ω)"]
theorem box_obstacle_existsUnique (hab : ∀ j, a j < b j)
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
    (hκ_meas : ∀ i, AEStronglyMeasurable (κ i) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_low : ∀ i, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ i x)
    (hκ_bnd : ∀ i, ∀ᵐ x ∂boxMeasure a b, |κ i x| ≤ κ_max)
    (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
    (ψ : Lp ℝ 2 (boxMeasure a b)) (hne : (obstacleSet a b ψ).Nonempty)
    (ℓ : StrongDual ℝ (BoxH1Zero a b)) :
    let aD := ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
    ∃! u : BoxH1Zero a b, u ∈ obstacleSet a b ψ ∧
      ∀ v ∈ obstacleSet a b ψ, ℓ (v - u) ≤ aD u (v - u) :=
  lions_stampacchia_existsUnique
    (ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd)
    (ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas hκ_min hκ_max hc_max
      hκ_low hκ_bnd hc_low hc_bnd)
    (convex_obstacleSet a b ψ) (isClosed_obstacleSet a b ψ) hne ℓ

/-- **Distributional complementarity sign** (`-div(κ ∇u) + c₀ u - ℓ ≥ 0` in `H⁻¹(Ω)`)
([kinderlehrer2000], Chapter II, §5): testing the obstacle VI with `v = u + φ` for any
nonnegative `φ ∈ H¹₀(Ω)` yields `ℓ φ ≤ a_D u φ`. -/
@[main_result, cite kinderlehrer2000 "Chapter II, Section 5, Complementarity inequality"]
theorem box_obstacle_supersolution_sign
    {aD : BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ}
    {ψ : Lp ℝ 2 (boxMeasure a b)} {ℓ : StrongDual ℝ (BoxH1Zero a b)}
    {u : BoxH1Zero a b} (hu : u ∈ obstacleSet a b ψ)
    (hvi : ∀ v ∈ obstacleSet a b ψ, ℓ (v - u) ≤ aD u (v - u))
    {φ : BoxH1Zero a b} (hφ : (0 : BoxSpace n → ℝ) ≤ᵐ[boxMeasure a b] h1ZeroVal a b φ) :
    ℓ φ ≤ aD u φ := by
  have hmem : u + φ ∈ obstacleSet a b ψ := by
    change ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (u + φ)
    rw [map_add]
    filter_upwards [hu, hφ, Lp.coeFn_add (h1ZeroVal a b u) (h1ZeroVal a b φ)] with x hux hφx hadd
    rw [hadd, Pi.add_apply]
    rw [Pi.zero_apply] at hφx
    linarith
  have h := hvi (u + φ) hmem
  simpa using h

/-- **Exact PDE off the coincidence set** ([kinderlehrer2000], Chapter II, §5):
for any test function `φ ∈ H¹₀(Ω)` satisfying `|φ| ≤ u - ψ` a.e. (in particular, supported
inside the non-contact region `{u > ψ}`), `a_D u φ = ℓ φ`. -/
theorem box_obstacle_noncontact_eq
    {aD : BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ}
    {ψ : Lp ℝ 2 (boxMeasure a b)} {ℓ : StrongDual ℝ (BoxH1Zero a b)}
    {u : BoxH1Zero a b}
    (hvi : ∀ v ∈ obstacleSet a b ψ, ℓ (v - u) ≤ aD u (v - u))
    {φ : BoxH1Zero a b}
    (hφ : ∀ᵐ x ∂boxMeasure a b, |h1ZeroVal a b φ x| ≤ h1ZeroVal a b u x - ψ x) :
    aD u φ = ℓ φ := by
  have hplus : u + φ ∈ obstacleSet a b ψ := by
    change ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (u + φ)
    rw [map_add]
    filter_upwards [hφ, Lp.coeFn_add (h1ZeroVal a b u) (h1ZeroVal a b φ)] with x hx hadd
    rw [hadd, Pi.add_apply]
    linarith [(abs_le.mp hx).1]
  have hminus : u - φ ∈ obstacleSet a b ψ := by
    change ψ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (u - φ)
    rw [map_sub]
    filter_upwards [hφ, Lp.coeFn_sub (h1ZeroVal a b u) (h1ZeroVal a b φ)] with x hx hsub
    rw [hsub, Pi.sub_apply]
    linarith [(abs_le.mp hx).2]
  have h1 : ℓ φ ≤ aD u φ := by simpa using hvi (u + φ) hplus
  have h2 : ℓ (-φ) ≤ aD u (-φ) := by simpa [sub_eq_add_neg] using hvi (u - φ) hminus
  simp only [map_neg] at h2
  linarith

/-- **Weak comparison principle / monotonicity for the elliptic obstacle problem**
([kinderlehrer2000], Chapter II, Theorem 6.4).
If `ψ₁ ≤ᵐ ψ₂` and `f₁ ≤ᵐ f₂` in `L²(Ω)`, and `w ∈ BoxH1Zero a b` realizes the positive part
`(u₁ - u₂)⁺` with the weak Stampacchia gradient property `a_D (u₁ - u₂) w = a_D w w` (and
`a_D` coercive on `BoxH1Zero`), then `u₁ ≤ᵐ u₂` a.e. on `Ω`. -/
@[main_result, cite kinderlehrer2000 "Chapter II, Theorem 6.4, Comparison principle for obstacles"]
theorem box_obstacle_comparison
    {aD : BoxH1Zero a b →L[ℝ] BoxH1Zero a b →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c) (hco : ∀ v : BoxH1Zero a b, c * ‖v‖ * ‖v‖ ≤ aD v v)
    {ψ₁ ψ₂ f₁ f₂ : Lp ℝ 2 (boxMeasure a b)}
    (hψ : ψ₁ ≤ᵐ[boxMeasure a b] ψ₂) (hf : f₁ ≤ᵐ[boxMeasure a b] f₂)
    {u₁ u₂ w : BoxH1Zero a b}
    (hu₁ : u₁ ∈ obstacleSet a b ψ₁)
    (hvi₁ : ∀ v ∈ obstacleSet a b ψ₁, h1ZeroL2Dual a b f₁ (v - u₁) ≤ aD u₁ (v - u₁))
    (hu₂ : u₂ ∈ obstacleSet a b ψ₂)
    (hvi₂ : ∀ v ∈ obstacleSet a b ψ₂, h1ZeroL2Dual a b f₂ (v - u₂) ≤ aD u₂ (v - u₂))
    (hw_val : ∀ᵐ x ∂boxMeasure a b,
      h1ZeroVal a b w x = max (h1ZeroVal a b u₁ x - h1ZeroVal a b u₂ x) 0)
    (hw_grad : aD (u₁ - u₂) w = aD w w) :
    h1ZeroVal a b u₁ ≤ᵐ[boxMeasure a b] h1ZeroVal a b u₂ := by
  have hv₁_mem : u₁ - w ∈ obstacleSet a b ψ₁ := by
    change ψ₁ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (u₁ - w)
    rw [map_sub]
    filter_upwards [hu₁, hu₂, hψ, hw_val,
      Lp.coeFn_sub (h1ZeroVal a b u₁) (h1ZeroVal a b w)] with x h1 h2 hψx hwx hsub
    rw [hsub, Pi.sub_apply, hwx]
    rcases le_total (h1ZeroVal a b u₁ x) (h1ZeroVal a b u₂ x) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero]; exact h1
    · rw [max_eq_left (sub_nonneg.mpr hle)]; linarith
  have hv₂_mem : u₂ + w ∈ obstacleSet a b ψ₂ := by
    change ψ₂ ≤ᵐ[boxMeasure a b] h1ZeroVal a b (u₂ + w)
    rw [map_add]
    filter_upwards [hu₂, hw_val,
      Lp.coeFn_add (h1ZeroVal a b u₂) (h1ZeroVal a b w)] with x h2 hwx hadd
    rw [hadd, Pi.add_apply, hwx]
    linarith [le_max_right (h1ZeroVal a b u₁ x - h1ZeroVal a b u₂ x) 0]
  have h1 := hvi₁ (u₁ - w) hv₁_mem
  have h2 := hvi₂ (u₂ + w) hv₂_mem
  have h1' : -h1ZeroL2Dual a b f₁ w ≤ -aD u₁ w := by
    simpa [sub_eq_add_neg, map_neg] using h1
  have h2' : h1ZeroL2Dual a b f₂ w ≤ aD u₂ w := by
    simpa using h2
  have ha_le : aD w w ≤ h1ZeroL2Dual a b (f₁ - f₂) w := by
    have : aD (u₁ - u₂) w ≤ h1ZeroL2Dual a b (f₁ - f₂) w := by
      rw [map_sub, sub_apply, map_sub, sub_apply]
      linarith
    linarith [hw_grad]
  have hrhs_np : h1ZeroL2Dual a b (f₁ - f₂) w ≤ 0 := by
    rw [h1ZeroL2Dual_apply, L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hf, hw_val, Lp.coeFn_sub f₁ f₂] with x hfx hwx hsub
    rw [Pi.zero_apply, RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hwx]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr hfx)
  have hw_zero : w = 0 := by
    have hle : c * ‖w‖ * ‖w‖ ≤ 0 := (hco w).trans (ha_le.trans hrhs_np)
    by_contra hne
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have hmul : 0 < c * ‖w‖ * ‖w‖ := by positivity
    linarith
  filter_upwards [hw_val, Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hwx hz
  rw [hw_zero, map_zero, hz, Pi.zero_apply] at hwx
  have hmax : max (h1ZeroVal a b u₁ x - h1ZeroVal a b u₂ x) 0 = 0 := hwx.symm
  linarith [le_max_left (h1ZeroVal a b u₁ x - h1ZeroVal a b u₂ x) 0]

end BoxObstacle

end OptimizationDynamics.PDE.Elliptic
