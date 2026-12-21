/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Banach-space Hartman–Grobman local and global conjugacy (`3.17`)

Formalizes the Hartman–Grobman topological linearization theorem in arbitrary real Banach spaces
`E` without finite-dimensionality or Hilbert inner products (`[pugh1969]`):

1. `HyperbolicLinearMap E`: a continuous linear automorphism `A : E ≃L[ℝ] E` with a commuting
   bounded projection `P : E →L[ℝ] E` splitting `E = ker P ⊕ ker (1 - P)` into exponentially
   contracting (`‖A x‖ ≤ rs ‖x‖`) and expanding (`‖A⁻¹ x‖ ≤ ru ‖x‖`) subspaces with
   `0 ≤ rs, ru < 1`.
2. `HyperbolicLinearMap.perturbedHomeomorph`: for any bounded Lipschitz perturbation `g : E →ᵇ E`
   with `‖A⁻¹‖ * L < 1`, `F(x) = A x + g x` is a global homeomorphism of `E`.
3. `hartman_grobman_global_banach`: for any two sufficiently small bounded Lipschitz perturbations
   `g₁, g₂ : E →ᵇ E` (and in particular `g₂ = 0`), there is a unique bounded-displacement
   homeomorphism `H : E ≃ₜ E` (`H x = x + h x` with `h : E →ᵇ E`) conjugating `A + g₁` to
   `A + g₂` (and preserving `0` when `g₁ 0 = g₂ 0 = 0`).
4. `hartman_grobman_local_banach`: via a norm-based radial Lipschitz cutoff
   `χ_r(x) = max 0 (min 1 (2 - ‖x‖ / r))` requiring no norm smoothness, any strictly differentiable
   map `F : E → E` with `F 0 = 0` and hyperbolic derivative `A` at `0` is locally topologically
   conjugate to `A` on a ball around `0`.
-/

@[expose] public section

open Filter Metric Set Topology BoundedContinuousFunction

namespace OptimizationDynamics.Dynamics

section HyperbolicSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A hyperbolic linear automorphism `A : E ≃L[ℝ] E` on a real Banach space `E`: a commuting
bounded projection `P` decomposes `E = E_s ⊕ E_u` where `E_s = ker P` contracts under `A` by
`rs < 1` and `E_u = ker (1 - P)` contracts under `A⁻¹` by `ru < 1`. -/
structure HyperbolicLinearMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Hyperbolic continuous linear automorphism of `E`. -/
  A : E ≃L[ℝ] E
  /-- Bounded spectral projection onto the unstable subspace `E_u`. -/
  P : E →L[ℝ] E
  /-- `P` is idempotent. -/
  P_idem : P * P = P
  /-- `A` commutes with `P`. -/
  comm : A.toContinuousLinearMap * P = P * A.toContinuousLinearMap
  /-- Stable contraction factor. -/
  rs : ℝ
  /-- Unstable inverse contraction factor. -/
  ru : ℝ
  /-- Nonnegativity of `rs`. -/
  r_s_nonneg : 0 ≤ rs
  /-- Strict contraction of `rs`. -/
  r_s_lt_one : rs < 1
  /-- Nonnegativity of `ru`. -/
  r_u_nonneg : 0 ≤ ru
  /-- Strict contraction of `ru`. -/
  r_u_lt_one : ru < 1
  /-- Contraction of `A` on the stable subspace `ker P`. -/
  norm_s_le : ∀ x : E, P x = 0 → ‖A x‖ ≤ rs * ‖x‖
  /-- Contraction of `A⁻¹` on the unstable subspace `ker (1 - P) = range P`. -/
  norm_u_inv_le : ∀ x : E, P x = x → ‖A.symm x‖ ≤ ru * ‖x‖

namespace HyperbolicLinearMap

variable (S : HyperbolicLinearMap E)

/-- Complementary projection `Q = 1 - P` onto the stable subspace `E_s`. -/
def Q : E →L[ℝ] E := 1 - S.P

/-- Closed stable subspace `E_s = ker P`. -/
def stableSub : Submodule ℝ E := LinearMap.ker S.P.toLinearMap

/-- Closed unstable subspace `E_u = ker (1 - P)`. -/
def unstableSub : Submodule ℝ E := LinearMap.ker S.Q.toLinearMap

lemma P_apply_idem (x : E) : S.P (S.P x) = S.P x := by
  have := congrArg (fun L : E →L[ℝ] E ↦ L x) S.P_idem
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this

lemma Q_apply (x : E) : S.Q x = x - S.P x := rfl

lemma P_Q (x : E) : S.P (S.Q x) = 0 := by
  simp only [Q_apply, map_sub, P_apply_idem, sub_self]

lemma Q_P (x : E) : S.Q (S.P x) = 0 := by
  simp only [Q_apply, P_apply_idem, sub_self]

lemma Q_apply_idem (x : E) : S.Q (S.Q x) = S.Q x := by
  have := S.P_Q x
  rw [Q_apply, this, sub_zero]

lemma add_Q_P (x : E) : S.Q x + S.P x = x := by
  simp only [Q_apply, sub_add_cancel]

lemma P_A (x : E) : S.P (S.A x) = S.A (S.P x) := by
  have := congrArg (fun L : E →L[ℝ] E ↦ L x) S.comm.symm
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using this

lemma Q_A (x : E) : S.Q (S.A x) = S.A (S.Q x) := by
  simp only [Q_apply, map_sub, P_A]

lemma P_A_symm (x : E) : S.P (S.A.symm x) = S.A.symm (S.P x) := by
  apply S.A.injective
  have h := S.P_A (S.A.symm x)
  rw [S.A.apply_symm_apply] at h
  rw [h, S.A.apply_symm_apply]

lemma Q_A_symm (x : E) : S.Q (S.A.symm x) = S.A.symm (S.Q x) := by
  simp only [Q_apply, map_sub, P_A_symm]

lemma isClosed_stableSub : IsClosed (S.stableSub : Set E) :=
  isClosed_singleton.preimage S.P.continuous

lemma isClosed_unstableSub : IsClosed (S.unstableSub : Set E) :=
  isClosed_singleton.preimage S.Q.continuous

instance completeSpace_stableSub [CompleteSpace E] : CompleteSpace S.stableSub :=
  S.isClosed_stableSub.completeSpace_coe

instance completeSpace_unstableSub [CompleteSpace E] : CompleteSpace S.unstableSub :=
  S.isClosed_unstableSub.completeSpace_coe

/-- Continuous projection from `E` to `E_s`. -/
def toStable : E →L[ℝ] S.stableSub :=
  S.Q.codRestrict S.stableSub fun x ↦ S.P_Q x

/-- Continuous projection from `E` to `E_u`. -/
def toUnstable : E →L[ℝ] S.unstableSub :=
  S.P.codRestrict S.unstableSub fun x ↦ S.Q_P x

/-- `A` restricted as a continuous linear map on `E_s`. -/
def AStable : S.stableSub →L[ℝ] S.stableSub :=
  (S.A.toContinuousLinearMap.comp S.stableSub.subtypeL).codRestrict S.stableSub fun x ↦ by
    change S.P (S.A x.1) = 0
    rw [S.P_A, show S.P x.1 = 0 from x.2, map_zero]

/-- `A⁻¹` restricted as a continuous linear map on `E_u`. -/
def AUnstableInv : S.unstableSub →L[ℝ] S.unstableSub :=
  (S.A.symm.toContinuousLinearMap.comp S.unstableSub.subtypeL).codRestrict S.unstableSub fun x ↦ by
    change S.Q (S.A.symm x.1) = 0
    rw [S.Q_A_symm, show S.Q x.1 = 0 from x.2, map_zero]

lemma norm_AStable_le (x : S.stableSub) : ‖S.AStable x‖ ≤ S.rs * ‖x‖ :=
  S.norm_s_le x.1 x.2

lemma norm_AUnstableInv_le (x : S.unstableSub) : ‖S.AUnstableInv x‖ ≤ S.ru * ‖x‖ := by
  have hx : S.P x.1 = x.1 := by
    have hq : x.1 - S.P x.1 = 0 := x.2
    exact (sub_eq_zero.mp hq).symm
  exact S.norm_u_inv_le x.1 hx

/-- Reverse hyperbolic splitting `A⁻¹`, swapping stable and unstable subspaces. -/
def symm : HyperbolicLinearMap E where
  A := S.A.symm
  P := S.Q
  P_idem := by
    ext x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Q_apply_idem]
  comm := by
    ext x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Q_A_symm]
  rs := S.ru
  ru := S.rs
  r_s_nonneg := S.r_u_nonneg
  r_s_lt_one := S.r_u_lt_one
  r_u_nonneg := S.r_s_nonneg
  r_u_lt_one := S.r_s_lt_one
  norm_s_le x hx := by
    have hPx : S.P x = x := (sub_eq_zero.mp hx).symm
    exact S.norm_u_inv_le x hPx
  norm_u_inv_le x hx := by
    have hPx : S.P x = 0 := by
      have : x - S.P x = x := hx
      have := sub_eq_self.mp this
      exact this
    simpa only [ContinuousLinearEquiv.symm_symm] using S.norm_s_le x hPx

end HyperbolicLinearMap

end HyperbolicSplitting

section PerturbedHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For a continuous linear equivalence `A` and a bounded Lipschitz perturbation `g : E →ᵇ E` with
`‖A⁻¹‖ * L < 1`, the map `F(x) = A x + g x` is a global homeomorphism of `E` whose inverse also
differs from `A⁻¹` by a bounded Lipschitz map. -/
noncomputable def HyperbolicLinearMap.perturbedHomeomorph (S : HyperbolicLinearMap E) (g : E →ᵇ E)
    {L : NNReal} (hg : LipschitzWith L g)
    (hL : ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) < 1) : E ≃ₜ E := by
  let κ : NNReal := ⟨‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ), by positivity⟩
  let T : E → E → E := fun y x ↦ S.A.symm (y - g x)
  have hT_contr : ∀ y : E, ContractingWith κ (T y) := fun y ↦ by
    refine ⟨by exact_mod_cast hL, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    simp only [T, dist_eq_norm, ← map_sub]
    calc ‖S.A.symm ((y - g x₁) - (y - g x₂))‖
        = ‖S.A.symm (g x₂ - g x₁)‖ := by congr 1; abel
      _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * ‖g x₂ - g x₁‖ :=
          S.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * ((L : ℝ) * ‖x₂ - x₁‖) :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hg.dist_le_mul x₂ x₁)
            (norm_nonneg _)
      _ = (κ : ℝ) * ‖x₁ - x₂‖ := by
          rw [norm_sub_rev x₂ x₁]
          change _ = (‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ)) * _
          ring
  let invF : E → E := fun y ↦ (hT_contr y).fixedPoint (T y)
  have hleft : ∀ x : E, invF (S.A x + g x) = x := fun x ↦ by
    have hx_fix : T (S.A x + g x) x = x := by
      dsimp only [T]; rw [add_sub_cancel_right, S.A.symm_apply_apply]
    exact ((hT_contr (S.A x + g x)).fixedPoint_unique hx_fix).symm
  have hright : ∀ y : E, S.A (invF y) + g (invF y) = y := fun y ↦ by
    have hfix : S.A.symm (y - g (invF y)) = invF y := (hT_contr y).fixedPoint_isFixedPt
    have := congrArg S.A hfix
    rw [S.A.apply_symm_apply] at this
    exact eq_of_sub_eq_zero (by rw [← this]; abel)
  have hcont_inv : Continuous invF := by
    refine (LipschitzWith.of_dist_le_mul
      (K := ⟨‖S.A.symm.toContinuousLinearMap‖ / (1 - (κ : ℝ)),
        div_nonneg (norm_nonneg _) (sub_pos.mpr (by exact_mod_cast hL)).le⟩)
      fun y₁ y₂ ↦ ?_).continuous
    have h1 : invF y₁ = S.A.symm (y₁ - g (invF y₁)) := (hT_contr y₁).fixedPoint_isFixedPt.symm
    have h2 : invF y₂ = S.A.symm (y₂ - g (invF y₂)) := (hT_contr y₂).fixedPoint_isFixedPt.symm
    have hdist : dist (invF y₁) (invF y₂) ≤
        ‖S.A.symm.toContinuousLinearMap‖ * dist y₁ y₂ +
          (κ : ℝ) * dist (invF y₁) (invF y₂) := by
      have hsub_eq : invF y₁ - invF y₂ =
          S.A.symm ((y₁ - y₂) + (g (invF y₂) - g (invF y₁))) := by
        conv_lhs => rw [h1, h2]
        rw [← map_sub]; congr 1; abel
      conv_lhs => rw [dist_eq_norm, hsub_eq]
      calc ‖S.A.symm ((y₁ - y₂) + (g (invF y₂) - g (invF y₁)))‖
          ≤ ‖S.A.symm.toContinuousLinearMap‖ * ‖(y₁ - y₂) + (g (invF y₂) - g (invF y₁))‖ :=
              S.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * (‖y₁ - y₂‖ + ‖g (invF y₂) - g (invF y₁)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖S.A.symm.toContinuousLinearMap‖ *
              (‖y₁ - y₂‖ + (L : ℝ) * ‖invF y₂ - invF y₁‖) :=
              mul_le_mul_of_nonneg_left (add_le_add_right (by
                have h := hg.dist_le_mul (invF y₂) (invF y₁)
                rw [dist_eq_norm, dist_eq_norm] at h; exact h) _) (norm_nonneg _)
        _ = ‖S.A.symm.toContinuousLinearMap‖ * dist y₁ y₂ +
              (κ : ℝ) * dist (invF y₁) (invF y₂) := by
              rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (invF y₂)]
              change _ = _ + (‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ)) * _
              ring
    have hpos : 0 < 1 - (κ : ℝ) := sub_pos.mpr (by exact_mod_cast hL)
    change dist (invF y₁) (invF y₂) ≤
      (‖S.A.symm.toContinuousLinearMap‖ / (1 - (κ : ℝ))) * dist y₁ y₂
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
  exact
    { toFun := fun x ↦ S.A x + g x
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := S.A.continuous.add g.continuous
      continuous_invFun := hcont_inv }

end PerturbedHomeomorph

section HartmanGrobman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Product Banach space `(E →ᵇ E_s) × (E →ᵇ E_u)` of bounded continuous displacements along the
hyperbolic splitting of `S`. -/
abbrev HGDispSpace (S : HyperbolicLinearMap E) :=
  (E →ᵇ S.stableSub) × (E →ᵇ S.unstableSub)

/-- Reassemble a displacement `h(x) = hs(x) + hu(x)` from its stable and unstable components. -/
def hgCombine {S : HyperbolicLinearMap E} (p : HGDispSpace S) (x : E) : E :=
  (p.1 x).1 + (p.2 x).1

omit [CompleteSpace E] in
lemma hgCombine_norm_sub_le {S : HyperbolicLinearMap E} (p₁ p₂ : HGDispSpace S) (x : E) :
    ‖hgCombine p₁ x - hgCombine p₂ x‖ ≤ 2 * dist p₁ p₂ := by
  have heq : hgCombine p₁ x - hgCombine p₂ x =
      ((p₁.1 x).1 - (p₂.1 x).1) + ((p₁.2 x).1 - (p₂.2 x).1) := by
    dsimp only [hgCombine]; abel
  rw [heq]
  have h1 : ‖(p₁.1 x).1 - (p₂.1 x).1‖ ≤ dist p₁.1 p₂.1 := by
    simpa [dist_eq_norm] using dist_coe_le_dist (f := p₁.1) (g := p₂.1) x
  have h2 : ‖(p₁.2 x).1 - (p₂.2 x).1‖ ≤ dist p₁.2 p₂.2 := by
    simpa [dist_eq_norm] using dist_coe_le_dist (f := p₁.2) (g := p₂.2) x
  have h3 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := le_max_left _ _
  have h4 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
  calc ‖((p₁.1 x).1 - (p₂.1 x).1) + ((p₁.2 x).1 - (p₂.2 x).1)‖
      ≤ ‖(p₁.1 x).1 - (p₂.1 x).1‖ + ‖(p₁.2 x).1 - (p₂.2 x).1‖ := norm_add_le _ _
    _ ≤ dist p₁ p₂ + dist p₁ p₂ := add_le_add (h1.trans h3) (h2.trans h4)
    _ = 2 * dist p₁ p₂ := by ring

omit [CompleteSpace E] in
lemma hgCombine_continuous {S : HyperbolicLinearMap E} (p : HGDispSpace S) :
    Continuous (hgCombine p) :=
  (continuous_subtype_val.comp p.1.continuous).add (continuous_subtype_val.comp p.2.continuous)

/-- **Core conjugacy fixed-point operator** for `H ∘ F₁ = F₂ ∘ H` where `Fᵢ = A + gᵢ` and
`H = id + hgCombine p`. -/
noncomputable def hgConjOp (S : HyperbolicLinearMap E) (F₁ : E ≃ₜ E) (g₁ g₂ : E →ᵇ E)
    (p : HGDispSpace S) : HGDispSpace S :=
  let h := hgCombine p
  let f1 : E →ᵇ S.stableSub :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ S.AStable (p.1 (F₁.symm x)) + S.toStable (g₂ (F₁.symm x + h (F₁.symm x)) -
        g₁ (F₁.symm x)),
        (S.AStable.continuous.comp (p.1.continuous.comp F₁.symm.continuous)).add
          (S.toStable.continuous.comp
            ((g₂.continuous.comp (F₁.symm.continuous.add
              ((hgCombine_continuous p).comp F₁.symm.continuous))).sub
              (g₁.continuous.comp F₁.symm.continuous)))⟩
      (2 * (‖S.AStable‖ * ‖p.1‖ + ‖S.toStable‖ * (‖g₂‖ + ‖g₁‖)))
      fun x y ↦ by
        have hb : ∀ z : E, ‖S.AStable (p.1 (F₁.symm z)) +
            S.toStable (g₂ (F₁.symm z + h (F₁.symm z)) - g₁ (F₁.symm z))‖ ≤
            ‖S.AStable‖ * ‖p.1‖ + ‖S.toStable‖ * (‖g₂‖ + ‖g₁‖) := fun z ↦ by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (S.AStable.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (p.1.norm_coe_le_norm _) (norm_nonneg _))
          · exact (S.toStable.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
                (add_le_add (g₂.norm_coe_le_norm _) (g₁.norm_coe_le_norm _))) (norm_nonneg _))
        calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
          _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ (‖S.AStable‖ * ‖p.1‖ + ‖S.toStable‖ * (‖g₂‖ + ‖g₁‖)) +
                (‖S.AStable‖ * ‖p.1‖ + ‖S.toStable‖ * (‖g₂‖ + ‖g₁‖)) :=
              add_le_add (hb x) (hb y)
          _ = _ := by ring
  let f2 : E →ᵇ S.unstableSub :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ S.AUnstableInv (p.2 (F₁ x) - S.toUnstable (g₂ (x + h x) - g₁ x)),
        S.AUnstableInv.continuous.comp
          ((p.2.continuous.comp F₁.continuous).sub
            (S.toUnstable.continuous.comp
              ((g₂.continuous.comp (continuous_id.add (hgCombine_continuous p))).sub
                g₁.continuous)))⟩
      (2 * (‖S.AUnstableInv‖ * (‖p.2‖ + ‖S.toUnstable‖ * (‖g₂‖ + ‖g₁‖))))
      fun x y ↦ by
        have hb : ∀ z : E, ‖S.AUnstableInv (p.2 (F₁ z) - S.toUnstable (g₂ (z + h z) - g₁ z))‖ ≤
            ‖S.AUnstableInv‖ * (‖p.2‖ + ‖S.toUnstable‖ * (‖g₂‖ + ‖g₁‖)) := fun z ↦ by
          refine (S.AUnstableInv.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_sub_le _ _).trans (add_le_add (p.2.norm_coe_le_norm _) ?_)
          exact (S.toUnstable.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (g₂.norm_coe_le_norm _) (g₁.norm_coe_le_norm _))) (norm_nonneg _))
        calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
          _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ _ + _ := add_le_add (hb x) (hb y)
          _ = _ := by ring
  (f1, f2)

omit [CompleteSpace E] in
lemma hgConjOp_contracting (S : HyperbolicLinearMap E) (F₁ : E ≃ₜ E) (g₁ g₂ : E →ᵇ E)
    {L : NNReal} (hg₂ : LipschitzWith L g₂)
    (hs : S.rs + 2 * ‖S.Q‖ * (L : ℝ) < 1)
    (hu : S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ) < 1) :
    let κ : NNReal :=
      ⟨max (S.rs + 2 * ‖S.Q‖ * (L : ℝ)) (S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ)),
        le_max_of_le_left (by positivity [S.r_s_nonneg])⟩
    ContractingWith κ (hgConjOp S F₁ g₁ g₂) := by
  intro κ
  refine ⟨by change (κ : ℝ) < 1; exact max_lt hs hu, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  refine max_le ?_ ?_
  · refine (dist_le (mul_nonneg κ.2 dist_nonneg)).mpr fun x ↦ ?_
    have hd : dist ((hgConjOp S F₁ g₁ g₂ p₁).1 x) ((hgConjOp S F₁ g₁ g₂ p₂).1 x) ≤
        (S.rs + 2 * ‖S.Q‖ * (L : ℝ)) * dist p₁ p₂ := by
      rw [dist_eq_norm]
      change ‖(S.AStable (p₁.1 (F₁.symm x)) +
          S.toStable (g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) - g₁ (F₁.symm x))) -
        (S.AStable (p₂.1 (F₁.symm x)) +
          S.toStable (g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x)) - g₁ (F₁.symm x)))‖ ≤ _
      have heq : (S.AStable (p₁.1 (F₁.symm x)) +
            S.toStable (g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) - g₁ (F₁.symm x))) -
          (S.AStable (p₂.1 (F₁.symm x)) +
            S.toStable (g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x)) - g₁ (F₁.symm x))) =
          S.AStable (p₁.1 (F₁.symm x) - p₂.1 (F₁.symm x)) +
          S.toStable (g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) -
            g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x))) := by
        apply Subtype.ext
        change (S.A (p₁.1 (F₁.symm x)).1 + S.Q _) - (S.A (p₂.1 (F₁.symm x)).1 + S.Q _) =
          S.A ((p₁.1 (F₁.symm x)).1 - (p₂.1 (F₁.symm x)).1) + S.Q _
        simp only [map_sub]; abel
      rw [heq]
      have h1 : ‖S.AStable (p₁.1 (F₁.symm x) - p₂.1 (F₁.symm x))‖ ≤ S.rs * dist p₁ p₂ :=
        (S.norm_AStable_le _).trans (mul_le_mul_of_nonneg_left
          ((by simpa [dist_eq_norm] using dist_coe_le_dist (f := p₁.1) (g := p₂.1) (F₁.symm x) :
            ‖p₁.1 (F₁.symm x) - p₂.1 (F₁.symm x)‖ ≤ dist p₁.1 p₂.1).trans (le_max_left _ _))
          S.r_s_nonneg)
      have h2 : ‖S.toStable (g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) -
            g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x)))‖ ≤
          2 * ‖S.Q‖ * (L : ℝ) * dist p₁ p₂ := by
        change ‖S.Q (g₂ _ - g₂ _)‖ ≤ _
        calc ‖S.Q (g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) -
              g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x)))‖
            ≤ ‖S.Q‖ * ‖g₂ (F₁.symm x + hgCombine p₁ (F₁.symm x)) -
                g₂ (F₁.symm x + hgCombine p₂ (F₁.symm x))‖ := S.Q.le_opNorm _
          _ ≤ ‖S.Q‖ * ((L : ℝ) * ‖(F₁.symm x + hgCombine p₁ (F₁.symm x)) -
                (F₁.symm x + hgCombine p₂ (F₁.symm x))‖) :=
              mul_le_mul_of_nonneg_left (by
                have h := hg₂.dist_le_mul (F₁.symm x + hgCombine p₁ (F₁.symm x))
                  (F₁.symm x + hgCombine p₂ (F₁.symm x))
                rw [dist_eq_norm, dist_eq_norm] at h; exact h)
                (norm_nonneg _)
          _ = ‖S.Q‖ * (L : ℝ) * ‖hgCombine p₁ (F₁.symm x) - hgCombine p₂ (F₁.symm x)‖ := by
              rw [show (F₁.symm x + hgCombine p₁ (F₁.symm x)) -
                (F₁.symm x + hgCombine p₂ (F₁.symm x)) =
                hgCombine p₁ (F₁.symm x) - hgCombine p₂ (F₁.symm x) by abel]; ring
          _ ≤ ‖S.Q‖ * (L : ℝ) * (2 * dist p₁ p₂) :=
              mul_le_mul_of_nonneg_left (hgCombine_norm_sub_le p₁ p₂ _)
                (mul_nonneg (norm_nonneg _) L.2)
          _ = 2 * ‖S.Q‖ * (L : ℝ) * dist p₁ p₂ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · refine (dist_le (mul_nonneg κ.2 dist_nonneg)).mpr fun x ↦ ?_
    have hd : dist ((hgConjOp S F₁ g₁ g₂ p₁).2 x) ((hgConjOp S F₁ g₁ g₂ p₂).2 x) ≤
        (S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ)) * dist p₁ p₂ := by
      rw [dist_eq_norm]
      change ‖S.AUnstableInv (p₁.2 (F₁ x) - S.toUnstable (g₂ (x + hgCombine p₁ x) - g₁ x)) -
        S.AUnstableInv (p₂.2 (F₁ x) - S.toUnstable (g₂ (x + hgCombine p₂ x) - g₁ x))‖ ≤ _
      rw [← map_sub]
      refine (S.norm_AUnstableInv_le _).trans ?_
      have heq : (p₁.2 (F₁ x) - S.toUnstable (g₂ (x + hgCombine p₁ x) - g₁ x)) -
          (p₂.2 (F₁ x) - S.toUnstable (g₂ (x + hgCombine p₂ x) - g₁ x)) =
          (p₁.2 (F₁ x) - p₂.2 (F₁ x)) -
          S.toUnstable (g₂ (x + hgCombine p₁ x) - g₂ (x + hgCombine p₂ x)) := by
        apply Subtype.ext
        change ((p₁.2 (F₁ x)).1 - S.P _) - ((p₂.2 (F₁ x)).1 - S.P _) =
          ((p₁.2 (F₁ x)).1 - (p₂.2 (F₁ x)).1) - S.P _
        simp only [map_sub]; abel
      rw [heq]
      have h1 : ‖p₁.2 (F₁ x) - p₂.2 (F₁ x)‖ ≤ dist p₁ p₂ :=
        (by simpa [dist_eq_norm] using dist_coe_le_dist (f := p₁.2) (g := p₂.2) (F₁ x) :
          ‖p₁.2 (F₁ x) - p₂.2 (F₁ x)‖ ≤ dist p₁.2 p₂.2).trans (le_max_right _ _)
      have h2 : ‖S.toUnstable (g₂ (x + hgCombine p₁ x) - g₂ (x + hgCombine p₂ x))‖ ≤
          2 * ‖S.P‖ * (L : ℝ) * dist p₁ p₂ := by
        change ‖S.P (g₂ _ - g₂ _)‖ ≤ _
        calc ‖S.P (g₂ (x + hgCombine p₁ x) - g₂ (x + hgCombine p₂ x))‖
            ≤ ‖S.P‖ * ‖g₂ (x + hgCombine p₁ x) - g₂ (x + hgCombine p₂ x)‖ := S.P.le_opNorm _
          _ ≤ ‖S.P‖ * ((L : ℝ) * ‖(x + hgCombine p₁ x) - (x + hgCombine p₂ x)‖) :=
              mul_le_mul_of_nonneg_left (by
                have h := hg₂.dist_le_mul (x + hgCombine p₁ x) (x + hgCombine p₂ x)
                rw [dist_eq_norm, dist_eq_norm] at h; exact h)
                (norm_nonneg _)
          _ = ‖S.P‖ * (L : ℝ) * ‖hgCombine p₁ x - hgCombine p₂ x‖ := by
              rw [show (x + hgCombine p₁ x) - (x + hgCombine p₂ x) =
                hgCombine p₁ x - hgCombine p₂ x by abel]; ring
          _ ≤ ‖S.P‖ * (L : ℝ) * (2 * dist p₁ p₂) :=
              mul_le_mul_of_nonneg_left (hgCombine_norm_sub_le p₁ p₂ _)
                (mul_nonneg (norm_nonneg _) L.2)
          _ = 2 * ‖S.P‖ * (L : ℝ) * dist p₁ p₂ := by ring
      calc S.ru * ‖(p₁.2 (F₁ x) - p₂.2 (F₁ x)) - S.toUnstable _‖
          ≤ S.ru * (‖p₁.2 (F₁ x) - p₂.2 (F₁ x)‖ + ‖S.toUnstable _‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) S.r_u_nonneg
        _ ≤ S.ru * (dist p₁ p₂ + 2 * ‖S.P‖ * (L : ℝ) * dist p₁ p₂) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) S.r_u_nonneg
        _ = (S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ)) * dist p₁ p₂ := by ring
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- A fixed point of `hgConjOp S F₁ g₁ g₂` yields the exact semi-conjugacy
`H (F₁ x) = A (H x) + g₂ (H x)`. -/
lemma hgConj_eq_of_isFixedPt (S : HyperbolicLinearMap E) (g₁ g₂ : E →ᵇ E)
    {L₁ : NNReal} (hg₁ : LipschitzWith L₁ g₁)
    (hL₁ : ‖S.A.symm.toContinuousLinearMap‖ * (L₁ : ℝ) < 1)
    {p : HGDispSpace S}
    (hp : hgConjOp S (S.perturbedHomeomorph g₁ hg₁ hL₁) g₁ g₂ p = p) (x : E) :
    let F₁ := S.perturbedHomeomorph g₁ hg₁ hL₁
    let H := fun z ↦ z + hgCombine p z
    H (F₁ x) = S.A (H x) + g₂ (H x) := by
  intro F₁ H
  have h1 : (hgConjOp S F₁ g₁ g₂ p).1 (F₁ x) = p.1 (F₁ x) :=
    congrArg (fun q : HGDispSpace S ↦ q.1 (F₁ x)) hp
  have h2 : (hgConjOp S F₁ g₁ g₂ p).2 x = p.2 x :=
    congrArg (fun q : HGDispSpace S ↦ q.2 x) hp
  have hQ_eq : (p.1 (F₁ x)).1 = S.A (p.1 x).1 + S.Q (g₂ (H x) - g₁ x) := by
    have hval := congrArg Subtype.val h1
    change S.A (p.1 (F₁.symm (F₁ x))).1 +
      S.Q (g₂ (F₁.symm (F₁ x) + hgCombine p (F₁.symm (F₁ x))) - g₁ (F₁.symm (F₁ x))) =
      (p.1 (F₁ x)).1 at hval
    rw [F₁.symm_apply_apply] at hval
    exact hval.symm
  have hP_eq : (p.2 (F₁ x)).1 = S.A (p.2 x).1 + S.P (g₂ (H x) - g₁ x) := by
    have hval := congrArg Subtype.val h2
    change S.A.symm ((p.2 (F₁ x)).1 - S.P (g₂ (H x) - g₁ x)) = (p.2 x).1 at hval
    have happ := congrArg S.A hval
    rw [S.A.apply_symm_apply] at happ
    exact eq_add_of_sub_eq happ
  calc H (F₁ x) = (S.A x + g₁ x) + ((p.1 (F₁ x)).1 + (p.2 (F₁ x)).1) := rfl
    _ = S.A x + g₁ x + (S.A (p.1 x).1 + S.Q (g₂ (H x) - g₁ x)) +
          (S.A (p.2 x).1 + S.P (g₂ (H x) - g₁ x)) := by rw [hQ_eq, hP_eq]; abel
    _ = S.A (x + ((p.1 x).1 + (p.2 x).1)) + g₁ x +
          (S.Q (g₂ (H x) - g₁ x) + S.P (g₂ (H x) - g₁ x)) := by
          simp only [map_add]; abel
    _ = S.A (H x) + g₁ x + (g₂ (H x) - g₁ x) := by rw [S.add_Q_P]; rfl
    _ = S.A (H x) + g₂ (H x) := by abel

/-- **Banach-space global Hartman–Grobman conjugacy theorem (`[pugh1969]`).** For any hyperbolic
linear automorphism `S` on an arbitrary real Banach space `E` and any bounded Lipschitz perturbation
`g : E →ᵇ E` with sufficiently small Lipschitz constant `L`, there exists a unique
bounded-displacement homeomorphism `H : E ≃ₜ E` (`∃ h : E →ᵇ E, ∀ x, H x = x + h x`) conjugating
`F(x) = S.A x + g x` to `S.A`: `∀ x, H (S.A x + g x) = S.A (H x)`. If `g 0 = 0`, then `H 0 = 0`.
This differs from `[pugh1969]` by phrasing the spectral contraction directly on the product
displacement space `(E →ᵇ E_s) × (E →ᵇ E_u)` with explicit Lipschitz threshold. -/
@[main_result, cite pugh1969 "Theorem 1, Banach-space Hartman-Grobman conjugacy"
  (relation := adapted)]
theorem hartman_grobman_global_banach (S : HyperbolicLinearMap E) (g : E →ᵇ E) {L : NNReal}
    (hg : LipschitzWith L g)
    (hLinv : ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) < 1)
    (hs : S.rs + 2 * ‖S.Q‖ * (L : ℝ) < 1)
    (hu : S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ) < 1) :
    (∃ (H : E ≃ₜ E) (h : E →ᵇ E),
      (∀ x, H x = x + h x) ∧
      (∀ x, H (S.A x + g x) = S.A (H x)) ∧
      (g 0 = 0 → H 0 = 0)) ∧
    (∀ (H₁ H₂ : E ≃ₜ E) (h₁ h₂ : E →ᵇ E),
      (∀ x, H₁ x = x + h₁ x) → (∀ x, H₂ x = x + h₂ x) →
      (∀ x, H₁ (S.A x + g x) = S.A (H₁ x)) → (∀ x, H₂ (S.A x + g x) = S.A (H₂ x)) →
      H₁ = H₂) := by
  let F := S.perturbedHomeomorph g hg hLinv
  let g0 : E →ᵇ E := 0
  have hg0 : LipschitzWith 0 g0 := LipschitzWith.const' 0
  have h0inv : ‖S.A.symm.toContinuousLinearMap‖ * ((0 : NNReal) : ℝ) < 1 := by simp
  have h0s : S.rs + 2 * ‖S.Q‖ * ((0 : NNReal) : ℝ) < 1 := by simpa using S.r_s_lt_one
  have h0u : S.ru + 2 * S.ru * ‖S.P‖ * ((0 : NNReal) : ℝ) < 1 := by simpa using S.r_u_lt_one
  have hc_fwd := hgConjOp_contracting S F g g0 hg0 h0s h0u
  have hc_bwd := hgConjOp_contracting S (S.perturbedHomeomorph g0 hg0 h0inv) g0 g hg hs hu
  let p := hc_fwd.fixedPoint (hgConjOp S F g g0)
  let q := hc_bwd.fixedPoint (hgConjOp S (S.perturbedHomeomorph g0 hg0 h0inv) g0 g)
  let h : E →ᵇ E := BoundedContinuousFunction.mkOfBound
    ⟨hgCombine p, hgCombine_continuous p⟩ (2 * (‖p.1‖ + ‖p.2‖)) fun x y ↦ by
      have hb : ∀ z, ‖hgCombine p z‖ ≤ ‖p.1‖ + ‖p.2‖ := fun z ↦
        (norm_add_le _ _).trans (add_le_add (p.1.norm_coe_le_norm z) (p.2.norm_coe_le_norm z))
      calc dist (hgCombine p x) (hgCombine p y) = ‖hgCombine p x - hgCombine p y‖ :=
            dist_eq_norm _ _
        _ ≤ ‖hgCombine p x‖ + ‖hgCombine p y‖ := norm_sub_le _ _
        _ ≤ (‖p.1‖ + ‖p.2‖) + (‖p.1‖ + ‖p.2‖) := add_le_add (hb x) (hb y)
        _ = 2 * (‖p.1‖ + ‖p.2‖) := by ring
  let k : E →ᵇ E := BoundedContinuousFunction.mkOfBound
    ⟨hgCombine q, hgCombine_continuous q⟩ (2 * (‖q.1‖ + ‖q.2‖)) fun x y ↦ by
      have hb : ∀ z, ‖hgCombine q z‖ ≤ ‖q.1‖ + ‖q.2‖ := fun z ↦
        (norm_add_le _ _).trans (add_le_add (q.1.norm_coe_le_norm z) (q.2.norm_coe_le_norm z))
      calc dist (hgCombine q x) (hgCombine q y) = ‖hgCombine q x - hgCombine q y‖ :=
            dist_eq_norm _ _
        _ ≤ ‖hgCombine q x‖ + ‖hgCombine q y‖ := norm_sub_le _ _
        _ ≤ (‖q.1‖ + ‖q.2‖) + (‖q.1‖ + ‖q.2‖) := add_le_add (hb x) (hb y)
        _ = 2 * (‖q.1‖ + ‖q.2‖) := by ring
  let Hfun : E → E := fun x ↦ x + h x
  let Kfun : E → E := fun y ↦ y + k y
  have hHF : ∀ x, Hfun (F x) = S.A (Hfun x) := fun x ↦ by
    have := hgConj_eq_of_isFixedPt S g g0 hg hLinv hc_fwd.fixedPoint_isFixedPt x
    change F x + hgCombine p (F x) = S.A (x + hgCombine p x) + (0 : E →ᵇ E) (x + hgCombine p x)
      at this
    change F x + hgCombine p (F x) = S.A (x + hgCombine p x)
    simpa only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, add_zero] using this
  have hKA : ∀ y, Kfun (S.A y) = F (Kfun y) := fun y ↦ by
    have := hgConj_eq_of_isFixedPt S g0 g hg0 h0inv hc_bwd.fixedPoint_isFixedPt y
    change (S.A y + (0 : E →ᵇ E) y) + hgCombine q (S.A y + (0 : E →ᵇ E) y) =
      S.A (y + hgCombine q y) + g (y + hgCombine q y) at this
    change S.A y + hgCombine q (S.A y) = S.A (y + hgCombine q y) + g (y + hgCombine q y)
    simpa only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, add_zero] using this
  -- Helper: uniqueness of bounded displacement semi-conjugacy `G ∘ F₁ = F₂ ∘ G`.
  have huniq : ∀ {g₁ g₂ : E →ᵇ E} {L₁ L₂ : NNReal} (hg₁ : LipschitzWith L₁ g₁)
      (hg₂ : LipschitzWith L₂ g₂) (hL₁ : ‖S.A.symm.toContinuousLinearMap‖ * (L₁ : ℝ) < 1)
      (hs₂ : S.rs + 2 * ‖S.Q‖ * (L₂ : ℝ) < 1) (hu₂ : S.ru + 2 * S.ru * ‖S.P‖ * (L₂ : ℝ) < 1)
      (d₁ d₂ : E →ᵇ E),
      (∀ x, (x + d₁ x) |> fun z ↦ (S.A x + g₁ x) + d₁ (S.A x + g₁ x) = S.A z + g₂ z) →
      (∀ x, (x + d₂ x) |> fun z ↦ (S.A x + g₁ x) + d₂ (S.A x + g₁ x) = S.A z + g₂ z) →
      d₁ = d₂ := by
    intro g₁ g₂ L₁ L₂ hg₁ hg₂ hL₁ hs₂ hu₂ d₁ d₂ hd₁ hd₂
    let F₁ := S.perturbedHomeomorph g₁ hg₁ hL₁
    have hc := hgConjOp_contracting S F₁ g₁ g₂ hg₂ hs₂ hu₂
    let toP : (E →ᵇ E) → HGDispSpace S := fun d ↦
      (BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ S.toStable (d x), S.toStable.continuous.comp d.continuous⟩
        (2 * (‖S.toStable‖ * ‖d‖)) fun x y ↦ by
          calc dist (S.toStable (d x)) (S.toStable (d y))
              = ‖S.toStable (d x) - S.toStable (d y)‖ := dist_eq_norm _ _
            _ ≤ ‖S.toStable (d x)‖ + ‖S.toStable (d y)‖ := norm_sub_le _ _
            _ ≤ ‖S.toStable‖ * ‖d‖ + ‖S.toStable‖ * ‖d‖ :=
                add_le_add ((S.toStable.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (d.norm_coe_le_norm _) (norm_nonneg _)))
                  ((S.toStable.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (d.norm_coe_le_norm _) (norm_nonneg _)))
            _ = _ := by ring,
       BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ S.toUnstable (d x), S.toUnstable.continuous.comp d.continuous⟩
        (2 * (‖S.toUnstable‖ * ‖d‖)) fun x y ↦ by
          calc dist (S.toUnstable (d x)) (S.toUnstable (d y))
              = ‖S.toUnstable (d x) - S.toUnstable (d y)‖ := dist_eq_norm _ _
            _ ≤ ‖S.toUnstable (d x)‖ + ‖S.toUnstable (d y)‖ := norm_sub_le _ _
            _ ≤ ‖S.toUnstable‖ * ‖d‖ + ‖S.toUnstable‖ * ‖d‖ :=
                add_le_add ((S.toUnstable.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (d.norm_coe_le_norm _) (norm_nonneg _)))
                  ((S.toUnstable.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (d.norm_coe_le_norm _) (norm_nonneg _)))
            _ = _ := by ring)
    have hfix : ∀ d : E →ᵇ E,
        (∀ x, (S.A x + g₁ x) + d (S.A x + g₁ x) = S.A (x + d x) + g₂ (x + d x)) →
        hgConjOp S F₁ g₁ g₂ (toP d) = toP d := fun d hd ↦ by
      have hcomb : ∀ z, hgCombine (toP d) z = d z := fun z ↦ S.add_Q_P (d z)
      apply Prod.ext
      · ext x
        have hdx := hd (F₁.symm x)
        have hFx : S.A (F₁.symm x) + g₁ (F₁.symm x) = x := F₁.apply_symm_apply x
        have hdx' : x + d x = S.A (F₁.symm x + d (F₁.symm x)) +
            g₂ (F₁.symm x + d (F₁.symm x)) := by
          rwa [hFx] at hdx
        have hsub : d x = S.A (d (F₁.symm x)) + (g₂ (F₁.symm x + d (F₁.symm x)) -
            g₁ (F₁.symm x)) := by
          rw [S.A.map_add] at hdx'
          have hadd := congrArg (fun z : E ↦ z - x) hdx'
          have heq_l : x + d x - x = d x := by abel
          have heq_r : S.A (F₁.symm x) + S.A (d (F₁.symm x)) + g₂ (F₁.symm x + d (F₁.symm x)) - x =
              S.A (d (F₁.symm x)) + (g₂ (F₁.symm x + d (F₁.symm x)) - g₁ (F₁.symm x)) := by
            rw [sub_eq_iff_eq_add]
            calc S.A (F₁.symm x) + S.A (d (F₁.symm x)) + g₂ (F₁.symm x + d (F₁.symm x))
                = S.A (d (F₁.symm x)) + (g₂ (F₁.symm x + d (F₁.symm x)) - g₁ (F₁.symm x)) +
                    (S.A (F₁.symm x) + g₁ (F₁.symm x)) := by abel
              _ = _ := by rw [hFx]
          rw [heq_l, heq_r] at hadd
          exact hadd
        change S.A (S.Q (d (F₁.symm x))) + S.Q (g₂ (F₁.symm x + hgCombine (toP d) (F₁.symm x)) -
          g₁ (F₁.symm x)) = S.Q (d x)
        rw [hcomb, hsub, S.Q.map_add, S.Q_A]
      · ext x
        have hdx := hd x
        change S.A.symm (S.P (d (F₁ x)) - S.P (g₂ (x + hgCombine (toP d) x) - g₁ x)) = S.P (d x)
        rw [hcomb]
        have hsub : d (F₁ x) - (g₂ (x + d x) - g₁ x) = S.A (d x) := by
          have hdx' : (S.A x + g₁ x) + d (F₁ x) = S.A (x + d x) + g₂ (x + d x) := hdx
          rw [S.A.map_add] at hdx'
          have hadd := congrArg (fun z : E ↦ z - S.A x - g₂ (x + d x)) hdx'
          have heq_l : S.A x + g₁ x + d (F₁ x) - S.A x - g₂ (x + d x) =
              d (F₁ x) - (g₂ (x + d x) - g₁ x) := by abel
          have heq_r : S.A x + S.A (d x) + g₂ (x + d x) - S.A x - g₂ (x + d x) = S.A (d x) := by
            abel
          rw [heq_l, heq_r] at hadd
          exact hadd
        rw [← map_sub, hsub, S.P_A, S.A.symm_apply_apply]
    have heq := (hc.fixedPoint_unique (hfix d₁ hd₁)).trans
      (hc.fixedPoint_unique (hfix d₂ hd₂)).symm
    ext x
    have h1 := congrArg (fun r : HGDispSpace S ↦ hgCombine r x) heq
    change S.Q (d₁ x) + S.P (d₁ x) = S.Q (d₂ x) + S.P (d₂ x) at h1
    rwa [S.add_Q_P, S.add_Q_P] at h1
  have hKH : ∀ x, Kfun (Hfun x) = x := fun x ↦ by
    let dKH : E →ᵇ E := BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ k (Hfun z) + h z, (k.continuous.comp (continuous_id.add h.continuous)).add
        h.continuous⟩
      (2 * (‖k‖ + ‖h‖)) fun x y ↦ by
        have hb : ∀ z, ‖k (Hfun z) + h z‖ ≤ ‖k‖ + ‖h‖ := fun z ↦
          (norm_add_le _ _).trans (add_le_add (k.norm_coe_le_norm _) (h.norm_coe_le_norm _))
        calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
          _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ (‖k‖ + ‖h‖) + (‖k‖ + ‖h‖) := add_le_add (hb x) (hb y)
          _ = 2 * (‖k‖ + ‖h‖) := by ring
    have hdKH_eq : dKH = 0 := huniq hg hg hLinv hs hu dKH 0
      (fun z ↦ by
        dsimp only
        change F z + (k (Hfun (F z)) + h (F z)) =
          S.A (z + (k (Hfun z) + h z)) + g (z + (k (Hfun z) + h z))
        have hstep : F z + (k (Hfun (F z)) + h (F z)) = Kfun (Hfun (F z)) := by
          dsimp only [Kfun, Hfun]; abel
        rw [hstep, show Hfun (F z) = S.A (Hfun z) from hHF z, hKA (Hfun z)]
        change S.A _ + g _ = S.A _ + g _
        congr 1 <;> (dsimp only [Kfun, Hfun]; abel))
      (fun z ↦ by simp)
    have hx0 := congrArg (fun d : E →ᵇ E ↦ d x) hdKH_eq
    change k (Hfun x) + h x = 0 at hx0
    calc Kfun (Hfun x) = x + (k (Hfun x) + h x) := by dsimp only [Kfun, Hfun]; abel
      _ = x := by rw [hx0, add_zero]
  have hHK : ∀ y, Hfun (Kfun y) = y := fun y ↦ by
    let dHK : E →ᵇ E := BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ h (Kfun z) + k z, (h.continuous.comp (continuous_id.add k.continuous)).add
        k.continuous⟩
      (2 * (‖h‖ + ‖k‖)) fun x y ↦ by
        have hb : ∀ z, ‖h (Kfun z) + k z‖ ≤ ‖h‖ + ‖k‖ := fun z ↦
          (norm_add_le _ _).trans (add_le_add (h.norm_coe_le_norm _) (k.norm_coe_le_norm _))
        calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
          _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ (‖h‖ + ‖k‖) + (‖h‖ + ‖k‖) := add_le_add (hb x) (hb y)
          _ = 2 * (‖h‖ + ‖k‖) := by ring
    have hdHK_eq : dHK = 0 := huniq hg0 hg0 h0inv h0s h0u dHK 0
      (fun z ↦ by
        change (S.A z + 0) + (h (Kfun (S.A z + 0)) + k (S.A z + 0)) =
          S.A (z + (h (Kfun z) + k z)) + 0
        simp only [add_zero]
        have hstep : S.A z + (h (Kfun (S.A z)) + k (S.A z)) = Hfun (Kfun (S.A z)) := by
          dsimp only [Hfun, Kfun]; abel
        rw [hstep, hKA z, hHF (Kfun z)]
        congr 1; dsimp only [Hfun, Kfun]; abel)
      (fun z ↦ by simp)
    have hy0 := congrArg (fun d : E →ᵇ E ↦ d y) hdHK_eq
    change h (Kfun y) + k y = 0 at hy0
    calc Hfun (Kfun y) = y + (h (Kfun y) + k y) := by dsimp only [Hfun, Kfun]; abel
      _ = y := by rw [hy0, add_zero]
  let H : E ≃ₜ E :=
    { toFun := Hfun
      invFun := Kfun
      left_inv := hKH
      right_inv := hHK
      continuous_toFun := continuous_id.add h.continuous
      continuous_invFun := continuous_id.add k.continuous }
  have hzero : g 0 = 0 → H 0 = 0 := fun hg_zero ↦ by
    have hF0 : F 0 = 0 := by change S.A 0 + g 0 = 0; rw [map_zero, hg_zero, add_zero]
    have hA_fix : S.A (H 0) = H 0 := by
      have h0 : Hfun (F 0) = S.A (Hfun 0) := hHF 0
      rw [hF0] at h0
      exact h0.symm
    have hQ0 : S.Q (H 0) = 0 := by
      have hle : ‖S.Q (H 0)‖ ≤ S.rs * ‖S.Q (H 0)‖ := by
        have h := S.norm_s_le (S.Q (H 0)) (S.P_Q (H 0))
        have hAQ : S.A (S.Q (H 0)) = S.Q (H 0) := by rw [← S.Q_A, hA_fix]
        rwa [hAQ] at h
      have h0 : ‖S.Q (H 0)‖ = 0 := le_antisymm
        (by nlinarith [S.r_s_lt_one, norm_nonneg (S.Q (H 0))]) (norm_nonneg _)
      exact norm_eq_zero.mp h0
    have hP0 : S.P (H 0) = 0 := by
      have hle : ‖S.P (H 0)‖ ≤ S.ru * ‖S.P (H 0)‖ := by
        have h := S.norm_u_inv_le (S.P (H 0)) (S.P_apply_idem (H 0))
        have hsym : S.A.symm (H 0) = H 0 := by
          apply S.A.injective; rw [S.A.apply_symm_apply, hA_fix]
        rw [← S.P_A_symm, hsym] at h; exact h
      have h0 : ‖S.P (H 0)‖ = 0 := le_antisymm
        (by nlinarith [S.r_u_lt_one, norm_nonneg (S.P (H 0))]) (norm_nonneg _)
      exact norm_eq_zero.mp h0
    rw [← S.add_Q_P (H 0), hQ0, hP0, add_zero]
  refine ⟨⟨H, h, fun _ ↦ rfl, fun x ↦ hHF x, hzero⟩, fun H₁ H₂ h₁ h₂ hH₁ hH₂ hc₁ hc₂ ↦ ?_⟩
  have heq_h : h₁ = h₂ := huniq hg hg0 hLinv h0s h0u h₁ h₂
    (fun x ↦ by
      have := hc₁ x; simp only [hH₁] at this; exact by
        change (S.A x + g x) + h₁ (S.A x + g x) = S.A (x + h₁ x) + 0
        rw [add_zero]; exact this)
    (fun x ↦ by
      have := hc₂ x; simp only [hH₂] at this; exact by
        change (S.A x + g x) + h₂ (S.A x + g x) = S.A (x + h₂ x) + 0
        rw [add_zero]; exact this)
  ext x; rw [hH₁, hH₂, heq_h]

/-- Radial piecewise-linear cutoff function `χ_r(x) = max 0 (min 1 (2 - ‖x‖ / r))` on any normed
space, equal to `1` on `closedBall 0 r`, `0` outside `ball 0 (2r)`, and `(1/r)`-Lipschitz without
requiring any smoothness of the norm. -/
noncomputable def radialCutoff (r : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (2 - ‖x‖ / r))

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma radialCutoff_eq_one {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) :
    radialCutoff r x = 1 := by
  have h1 : 1 ≤ 2 - ‖x‖ / r := by linarith [(div_le_one hr).mpr hx]
  simp [radialCutoff, min_eq_left h1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma radialCutoff_eq_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : 2 * r ≤ ‖x‖) :
    radialCutoff r x = 0 := by
  have h1 : 2 - ‖x‖ / r ≤ 0 := by
    have : 2 ≤ ‖x‖ / r := (le_div_iff₀ hr).mpr hx
    linarith
  have h2 : min (1 : ℝ) (2 - ‖x‖ / r) = 2 - ‖x‖ / r := min_eq_right (by linarith)
  simp [radialCutoff, h2, max_eq_left h1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma radialCutoff_nonneg (r : ℝ) (x : E) : 0 ≤ radialCutoff r x := le_max_left _ _

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma radialCutoff_le_one (r : ℝ) (x : E) : radialCutoff r x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma abs_radialCutoff_sub_le {r : ℝ} (hr : 0 < r) (x y : E) :
    |radialCutoff r x - radialCutoff r y| ≤ ‖x - y‖ / r := by
  have h1 : |radialCutoff r x - radialCutoff r y| ≤ |(2 - ‖x‖ / r) - (2 - ‖y‖ / r)| := by
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rw [abs_le]; constructor <;>
        (cases le_total 0 a <;> cases le_total 0 b <;>
          simp [*] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)])
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rw [abs_le]; constructor <;>
        (cases le_total 1 a <;> cases le_total 1 b <;>
          simp [*] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)])
    exact (hmax _ _).trans (hmin _ _)
  refine h1.trans ?_
  have heq : (2 - ‖x‖ / r) - (2 - ‖y‖ / r) = (‖y‖ - ‖x‖) / r := by ring
  rw [heq, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y) hr.le

/-- **Banach-space local Hartman–Grobman theorem (`[pugh1969]`).** If `F : E → E` fixes `0` and is
strictly Fréchet differentiable at `0` with hyperbolic derivative `S.A`, then there exist `r > 0`
and a global homeomorphism `H : E ≃ₜ E` fixing `0` that conjugates `F` to `S.A` on
`closedBall 0 r`: `∀ x, ‖x‖ ≤ r → H (F x) = S.A (H x)`. This differs from `[pugh1969]` by using
the norm-based Lipschitz radial cutoff `radialCutoff`, requiring no smooth bump functions on `E`. -/
@[main_result, cite pugh1969 "Theorem 1, local Hartman-Grobman theorem in Banach spaces"
  (relation := adapted)]
theorem hartman_grobman_local_banach (S : HyperbolicLinearMap E) {F : E → E}
    (hF0 : F 0 = 0) (hd : HasStrictFDerivAt F S.A.toContinuousLinearMap 0) :
    ∃ r > 0, ∃ H : E ≃ₜ E, H 0 = 0 ∧ ∀ x : E, ‖x‖ ≤ r → H (F x) = S.A (H x) := by
  let denom : ℝ :=
    1 + max ‖S.A.symm.toContinuousLinearMap‖ (max (2 * ‖S.Q‖) (2 * S.ru * ‖S.P‖))
  have hgap_pos : 0 < min (1 - S.rs) (1 - S.ru) :=
    lt_min (sub_pos.mpr S.r_s_lt_one) (sub_pos.mpr S.r_u_lt_one)
  let ε : ℝ := min 1 (min (1 - S.rs) (1 - S.ru)) / (6 * denom)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity [S.r_u_nonneg]
  have hε_pos : 0 < ε := div_pos (lt_min zero_lt_one hgap_pos) (by positivity)
  have ho := (hasStrictFDerivAt_iff_isLittleO (f := F)
    (f' := S.A.toContinuousLinearMap) (x := 0)).mp hd
  obtain ⟨δ, hδ_pos, hδ_lip⟩ := Metric.eventually_nhds_iff.mp (ho.bound hε_pos)
  let r : ℝ := δ / 3
  have hr_pos : 0 < r := by positivity
  let R : E → E := fun x ↦ F x - S.A x
  have hR0 : R 0 = 0 := by simp [R, hF0]
  have hR_lip : ∀ x y : E, ‖x‖ ≤ 2 * r → ‖y‖ ≤ 2 * r → ‖R x - R y‖ ≤ ε * ‖x - y‖ := by
    intro x y hx hy
    have hxb : (x, y) ∈ Metric.ball ((0 : E), (0 : E)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have h2r : 2 * r < δ := by dsimp only [r]; linarith
      exact ⟨by simpa [dist_zero_right] using hx.trans_lt h2r,
             by simpa [dist_zero_right] using hy.trans_lt h2r⟩
    have hb := hδ_lip hxb
    simp only [ContinuousLinearEquiv.coe_coe] at hb
    have heq : F x - F y - S.A (x - y) = R x - R y := by
      dsimp only [R]; rw [map_sub]; abel
    rw [heq] at hb
    exact hb
  have hR_norm : ∀ x : E, ‖x‖ ≤ 2 * r → ‖R x‖ ≤ ε * ‖x‖ := fun x hx ↦ by
    simpa [hR0] using hR_lip x 0 hx (by simp [hr_pos.le])
  let gfun : E → E := fun x ↦ radialCutoff r x • R x
  have hg_zero : gfun 0 = 0 := by simp [gfun, hR0]
  have hg_bound : ∀ x : E, ‖gfun x‖ ≤ 2 * r * ε := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 2 * r
    · calc ‖radialCutoff r x • R x‖ = radialCutoff r x * ‖R x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg r x)]
        _ ≤ 1 * (ε * ‖x‖) := mul_le_mul (radialCutoff_le_one r x) (hR_norm x hx)
            (norm_nonneg _) zero_le_one
        _ ≤ 2 * r * ε := by nlinarith [hε_pos]
    · have := radialCutoff_eq_zero hr_pos (le_of_not_ge hx)
      simp only [gfun, this, zero_smul, norm_zero]
      positivity
  let L : NNReal := ⟨3 * ε, by positivity⟩
  have hg_lip : LipschitzWith L gfun := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hcase : ∀ u v : E, ‖u‖ ≤ 2 * r → ‖gfun u - gfun v‖ ≤ 3 * ε * ‖u - v‖ := by
      intro u v hu
      by_cases hv : ‖v‖ ≤ 2 * r
      · have hsplit : gfun u - gfun v =
            radialCutoff r u • (R u - R v) + (radialCutoff r u - radialCutoff r v) • R v := by
          dsimp only [gfun]; rw [smul_sub (radialCutoff r u) (R u) (R v), sub_smul]; abel
        rw [hsplit]
        have h1 : ‖radialCutoff r u • (R u - R v)‖ ≤ ε * ‖u - v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg r u)]
          exact (mul_le_mul (radialCutoff_le_one r u) (hR_lip u v hu hv)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : ‖(radialCutoff r u - radialCutoff r v) • R v‖ ≤ 2 * ε * ‖u - v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |radialCutoff r u - radialCutoff r v| * ‖R v‖
              ≤ (‖u - v‖ / r) * (ε * (2 * r)) := mul_le_mul (abs_radialCutoff_sub_le hr_pos u v)
                  ((hR_norm v hv).trans (mul_le_mul_of_nonneg_left hv hε_pos.le))
                  (norm_nonneg _) (div_nonneg (norm_nonneg _) hr_pos.le)
            _ = 2 * ε * ‖u - v‖ := by field_simp [hr_pos.ne']
        exact (norm_add_le _ _).trans (by linarith)
      · have hv_ge : 2 * r ≤ ‖v‖ := le_of_not_ge hv
        have hcut_v : radialCutoff r v = 0 := radialCutoff_eq_zero hr_pos hv_ge
        simp only [gfun, hcut_v, zero_smul, sub_zero, norm_smul,
          Real.norm_of_nonneg (radialCutoff_nonneg r u)]
        calc radialCutoff r u * ‖R u‖
            = |radialCutoff r u - radialCutoff r v| * ‖R u‖ := by
                rw [hcut_v, sub_zero, abs_of_nonneg (radialCutoff_nonneg r u)]
          _ ≤ (‖u - v‖ / r) * (ε * (2 * r)) := mul_le_mul (abs_radialCutoff_sub_le hr_pos u v)
                ((hR_norm u hu).trans (mul_le_mul_of_nonneg_left hu hε_pos.le))
                (norm_nonneg _) (div_nonneg (norm_nonneg _) hr_pos.le)
          _ = 2 * ε * ‖u - v‖ := by field_simp [hr_pos.ne']
          _ ≤ 3 * ε * ‖u - v‖ := by nlinarith [hε_pos, norm_nonneg (u - v)]
    by_cases hx : ‖x‖ ≤ 2 * r
    · exact hcase x y hx
    · by_cases hy : ‖y‖ ≤ 2 * r
      · rw [norm_sub_rev, norm_sub_rev x y]; exact hcase y x hy
      · simp only [gfun, radialCutoff_eq_zero hr_pos (le_of_not_ge hx),
          radialCutoff_eq_zero hr_pos (le_of_not_ge hy), zero_smul, sub_self, norm_zero]
        positivity
  let g : E →ᵇ E := BoundedContinuousFunction.mkOfBound ⟨gfun, hg_lip.continuous⟩
    (2 * (2 * r * ε)) fun x y ↦ by
      calc dist (gfun x) (gfun y) = ‖gfun x - gfun y‖ := dist_eq_norm _ _
        _ ≤ ‖gfun x‖ + ‖gfun y‖ := norm_sub_le _ _
        _ ≤ (2 * r * ε) + (2 * r * ε) := add_le_add (hg_bound x) (hg_bound y)
        _ = _ := by ring
  have hL_bound : ∀ c : ℝ, 0 ≤ c → c ≤ denom → c * (L : ℝ) < min 1 (min (1 - S.rs) (1 - S.ru)) :=
    fun c _ hc ↦ by
      have hm_pos : 0 < min 1 (min (1 - S.rs) (1 - S.ru)) := lt_min zero_lt_one hgap_pos
      calc c * (3 * ε) ≤ denom * (3 * ε) := by nlinarith [hε_pos]
        _ = min 1 (min (1 - S.rs) (1 - S.ru)) / 2 := by
            dsimp only [ε]; field_simp [hdenom_pos.ne']; ring
        _ < min 1 (min (1 - S.rs) (1 - S.ru)) := by linarith
  have hLinv : ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) < 1 :=
    (hL_bound _ (norm_nonneg _) (by
      have hm := le_max_left ‖S.A.symm.toContinuousLinearMap‖ (max (2 * ‖S.Q‖) (2 * S.ru * ‖S.P‖))
      dsimp only [denom]; linarith)).trans_le (min_le_left _ _)
  have hs : S.rs + 2 * ‖S.Q‖ * (L : ℝ) < 1 := by
    have hlt := (hL_bound (2 * ‖S.Q‖) (by positivity) (by
      dsimp [denom]; linarith [le_trans (le_max_left (2 * ‖S.Q‖) (2 * S.ru * ‖S.P‖))
        (le_max_right ‖S.A.symm.toContinuousLinearMap‖ _)])).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hu : S.ru + 2 * S.ru * ‖S.P‖ * (L : ℝ) < 1 := by
    have hlt := (hL_bound (2 * S.ru * ‖S.P‖) (by positivity [S.r_u_nonneg]) (by
      dsimp [denom]; linarith [le_trans (le_max_right (2 * ‖S.Q‖) (2 * S.ru * ‖S.P‖))
        (le_max_right ‖S.A.symm.toContinuousLinearMap‖ _)])).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨⟨H, _, _, hHconj, hH0⟩, _⟩ := hartman_grobman_global_banach S g hg_lip hLinv hs hu
  refine ⟨r, hr_pos, H, hH0 hg_zero, fun x hx ↦ ?_⟩
  have heq : S.A x + g x = F x := by
    change S.A x + radialCutoff r x • (F x - S.A x) = F x
    rw [radialCutoff_eq_one hr_pos hx, one_smul]
    abel
  rw [← heq]
  exact hHconj x

end HartmanGrobman

end OptimizationDynamics.Dynamics
