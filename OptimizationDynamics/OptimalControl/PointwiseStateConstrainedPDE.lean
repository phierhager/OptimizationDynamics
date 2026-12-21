/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SobolevElliptic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Pointwise state-constrained elliptic PDE optimization and Radon-measure KKT systems

For 1D bounded-domain Dirichlet elliptic PDEs (`BoxH1Zero1D α₀ β₀ ↪ C([α₀, β₀])`)
controlled over arbitrary closed convex real Hilbert spaces `K ⊆ U`, we establish
Casas / Mackenroth pointwise state-constrained optimality theory:

1. **Banach Slater separation & Riesz–Markov Radon multipliers**: For convex programs
   on a real normed space constrained in `C(X)` on any nonempty compact T2 Borel space `X`,
   Slater's strict interiority constructs a finite regular Borel measure `μ : Measure X`
   satisfying exact complementary slackness (`μ {x | G(u*, x) < 0} = 0`) and the
   Radon-measure KKT variational inequality. Specializing `X = Icc α₀ β₀` gives upper/lower
   state obstacles; specializing `X = Bool × Icc α₀ β₀` gives bilateral obstacles
   `ψ₁ ≤ y(u) ≤ ψ₂` via two finite regular measures `μ₊, μ₋ : Measure (Icc α₀ β₀)`.
2. **Linear 1D Dirichlet PDE with pointwise state bounds** (`24.10`): Existence,
   uniqueness, and the concrete Casas optimality system with Radon-measure adjoint
   `p ∈ BoxH1Zero1D α₀ β₀` solving `a(v, p) = ⟪y(u*) - yd, v⟫_{L²} + ∫ v dμ` (and signed
   `dμ₊ - dμ₋` for bilateral constraints).
3. **Semilinear monotone 1D Dirichlet PDE with pointwise state bounds** (`24.11`):
   Global existence on `K ⊆ U` via `H¹₀ ↪ C⁰` Arzelà–Ascoli compactness and the
   Zowe–Kurcyusz / Casas linearized Slater Radon-measure adjoint optimality system.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction CompactlySupportedContinuousMap
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped InnerProductSpace BoundedContinuousFunction ENNReal CompactlySupported

namespace OptimizationDynamics.OptimalControl.PointwiseStateConstrained

section AbstractRadonSlater

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private lemma isOpen_pos_bcf :
    IsOpen {z : X →ᵇ ℝ | ∀ x : X, 0 < z x} := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  obtain ⟨x₀, _, hx₀_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty z₀.continuous.continuousOn
  refine ⟨z₀ x₀, hz₀ x₀, fun z hz x ↦ ?_⟩
  have hdist : ‖z - z₀‖ < z₀ x₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpt : |z x - z₀ x| ≤ ‖z - z₀‖ := (z - z₀).norm_coe_le_norm x
  have hmin : z₀ x₀ ≤ z₀ x := hx₀_min trivial
  linarith [neg_le_of_abs_le hpt]

omit [Nonempty X] in
private lemma riesz_measure_of_nonneg_dual
    (Λ : StrongDual ℝ (X →ᵇ ℝ))
    (hΛ_pos : ∀ z : X →ᵇ ℝ, (∀ x, 0 ≤ z x) → 0 ≤ Λ z) :
    ∃ μ : Measure X, μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ g : X →ᵇ ℝ, ∫ x, g x ∂μ = Λ g := by
  let toBCF : C_c(X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) :=
    { toFun := fun g ↦ BoundedContinuousFunction.mkOfCompact ⟨g, g.continuous⟩
      map_add' := fun g₁ g₂ ↦ by ext x; rfl
      map_smul' := fun c g ↦ by ext x; rfl }
  let Λc : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ (toBCF g)
      map_add' := fun g₁ g₂ ↦ by simp [toBCF, map_add]
      map_smul' := fun c g ↦ by simp [toBCF, map_smul]
      monotone' := fun g₁ g₂ hle ↦ by
        have hdiff : ∀ x, 0 ≤ (toBCF g₂ - toBCF g₁) x := fun x ↦ sub_nonneg.mpr (hle x)
        have hp := hΛ_pos (toBCF g₂ - toBCF g₁) hdiff
        rw [map_sub] at hp
        linarith }
  let μ := RealRMK.rieszMeasure Λc
  refine ⟨μ, RealRMK.regular_rieszMeasure Λc, inferInstance, fun g ↦ ?_⟩
  let gc : C_c(X, ℝ) := ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  have h1 := RealRMK.integral_rieszMeasure Λc gc
  have hgc : toBCF gc = g := by ext x; rfl
  change (∫ x, gc x ∂μ) = Λ g at h1 ⊢
  exact h1

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private lemma exists_neg_bound_of_lt_zero (g : X →ᵇ ℝ) (hg : ∀ x, g x < 0) :
    ∃ δ > 0, ∀ x, g x ≤ -δ := by
  obtain ⟨x₁, _, hx₁_max⟩ :=
    IsCompact.exists_isMaxOn (isCompact_univ (X := X)) Set.univ_nonempty g.continuous.continuousOn
  refine ⟨-(g x₁), neg_pos.mpr (hg x₁), fun x ↦ ?_⟩
  have hx : g x ≤ g x₁ := hx₁_max (mem_univ x); linarith

/-- **Banach–space Slater theorem with Riesz–Markov Radon measure multiplier**:
if `u* ∈ K` minimizes a convex Fréchet-differentiable objective `J` over
`{u ∈ K | ∀ x : X, G u x ≤ 0}` for a pointwise-convex Fréchet-differentiable map
`G : U → (X →ᵇ ℝ)` on a nonempty compact T2 Borel space `X`, and Slater's condition
`∃ v₀ ∈ K, ∀ x, G v₀ x < 0` holds, then there exists a finite regular Borel measure `μ`
on `X` satisfying complementary slackness (`∫ G u* dμ = 0` and `μ {x | G u* x < 0} = 0`)
and the Radon-measure KKT variational inequality. This statement differs from
[casasm1986] Theorem 5.2 by formulating the multiplier abstractly for any pointwise-convex
constraint map `G : U → (X →ᵇ ℝ)` on a compact Hausdorff Borel space. -/
@[main_result, cite casasm1986 "Theorem 5.2, Radon measure Lagrange multiplier"
  (relation := specializes)]
theorem exists_radonMultiplier_slater
    {K : Set U} (hK : Convex ℝ K)
    {J : U → ℝ} (hJ_conv : ConvexOn ℝ K J)
    {G : U → (X →ᵇ ℝ)}
    (hG_conv : ∀ x : X, ConvexOn ℝ K (fun u ↦ G u x))
    {u : U} {J' : StrongDual ℝ U} {G' : U →L[ℝ] (X →ᵇ ℝ)}
    (hJ_fderiv : HasFDerivAt J J' u) (hG_fderiv : HasFDerivAt G G' u)
    (hu : u ∈ K) (hfeas : ∀ x, G u x ≤ 0)
    (hmin : IsMinOn J {v ∈ K | ∀ x, G v x ≤ 0} u)
    (hslater : ∃ v₀ ∈ K, ∀ x, G v₀ x < 0) :
    ∃ μ : Measure X, μ.Regular ∧ IsFiniteMeasure μ ∧
      (∫ x, G u x ∂μ = 0) ∧ μ {x | G u x < 0} = 0 ∧
      ∀ v ∈ K, 0 ≤ J' (v - u) + ∫ x, (G' (v - u)) x ∂μ := by
  let C_K := (X →ᵇ ℝ)
  let W := ℝ × C_K
  let U_sep : Set W :=
    {w | ∃ y ∈ K, J y - J u < w.1 ∧ ∀ x : X, G y x < w.2 x}
  have hU_open : IsOpen U_sep := by
    have hEq : U_sep = ⋃ y : K, {w : W | J y.1 - J u < w.1} ∩
        {w : W | ∀ x : X, G y.1 x < w.2 x} := by
      ext w
      simp only [U_sep, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
    rw [hEq]
    refine isOpen_iUnion fun y ↦ (isOpen_lt continuous_const continuous_fst).inter ?_
    have hpre : {w : W | ∀ x : X, G y.1 x < w.2 x} =
        (fun w : W ↦ w.2 - G y.1) ⁻¹' {z : C_K | ∀ x : X, 0 < z x} := by
      ext w
      exact forall_congr' fun x ↦ by
        change G y.1 x < w.2 x ↔ 0 < w.2 x - G y.1 x
        exact (sub_pos).symm
    rw [hpre]
    exact (isOpen_pos_bcf (X := X)).preimage (continuous_snd.sub continuous_const)
  have hU_conv : Convex ℝ U_sep := by
    rintro a ⟨y, hy, hya, hga⟩ b ⟨z, hz, hzb, hgz⟩ c d hc hd hcd
    refine ⟨c • y + d • z, hK hy hz hc hd hcd, ?_, fun x ↦ ?_⟩
    · change J (c • y + d • z) - J u < c * a.1 + d * b.1
      have hh := hJ_conv.2 hy hz hc hd hcd
      simp only [smul_eq_mul] at hh
      have hlt : c * (J y - J u) + d * (J z - J u) < c * a.1 + d * b.1 := by
        rcases hc.eq_or_lt with hc₀ | hc₀
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hya.le hc)
            (mul_lt_mul_of_pos_left hzb (by linarith))
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hya hc₀)
            (mul_le_mul_of_nonneg_left hzb.le hd)
      nlinarith only [hh, hlt, congrArg (· * J u) hcd]
    · change G (c • y + d • z) x < c * a.2 x + d * b.2 x
      have hh := (hG_conv x).2 hy hz hc hd hcd
      simp only [smul_eq_mul] at hh
      apply hh.trans_lt
      rcases hc.eq_or_lt with hc₀ | hc₀
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hga x).le hc)
          (mul_lt_mul_of_pos_left (hgz x) (by linarith))
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hga x) hc₀)
          (mul_le_mul_of_nonneg_left (hgz x).le hd)
  have hno : (0 : W) ∉ U_sep := by
    rintro ⟨y, hy, hval, hgy⟩
    have hh : J u ≤ J y := hmin ⟨hy, fun x ↦ le_of_lt (hgy x)⟩
    change J y - J u < 0 at hval; linarith
  obtain ⟨P, hP⟩ := geometric_hahn_banach_open_point hU_conv hU_open hno
  let L : StrongDual ℝ W := -P
  have hL : ∀ w ∈ U_sep, 0 < L w := fun w hw ↦ by
    have hh := hP w hw
    rw [map_zero] at hh
    exact neg_pos.mpr hh
  let lam0 : ℝ := L (1, 0)
  let Λ : StrongDual ℝ C_K :=
    { toLinearMap :=
        { toFun := fun g ↦ L (0, g)
          map_add' := fun g₁ g₂ ↦ by
            have h : ((0 : ℝ), g₁ + g₂) = ((0 : ℝ), g₁) + ((0 : ℝ), g₂) := by
              ext <;> simp
            rw [h, L.map_add]
          map_smul' := fun c g ↦ by
            have h : ((0 : ℝ), c • g) = c • ((0 : ℝ), g) := by
              ext <;> simp
            rw [h, L.map_smul]
            rfl }
      cont := L.continuous.comp (continuous_const.prodMk continuous_id) }
  have hL_split : ∀ (r : ℝ) (g : C_K), L (r, g) = lam0 * r + Λ g := fun r g ↦ by
    have heq : (r, g) = r • ((1 : ℝ), (0 : C_K)) + ((0 : ℝ), g) := by ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul]
    simp [lam0, Λ, mul_comm]
  let oneC : C_K := BoundedContinuousFunction.const X 1
  have hB : ∀ y ∈ K, ∀ z : C_K, (∀ x, 0 ≤ z x) → 0 ≤ lam0 * (J y - J u) + Λ (G y + z) := by
    intro y hy z hz
    have hlim : Tendsto (fun ε : ℝ ↦ L (J y - J u + ε, G y + z + ε • oneC))
        (𝓝[>] 0) (𝓝 (L (J y - J u, G y + z))) := by
      have hc : Continuous (fun ε : ℝ ↦ L (J y - J u + ε, G y + z + ε • oneC)) :=
        L.continuous.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))
      have hh := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
      simpa only [add_zero, zero_smul] using hh.tendsto
    have hge : 0 ≤ L (J y - J u, G y + z) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      refine (hL _ ⟨y, hy, by linarith, fun x ↦ ?_⟩).le
      change G y x < (G y + z + ε • oneC) x
      change G y x < G y x + z x + ε * (1 : ℝ)
      linarith [hz x]
    rwa [hL_split] at hge
  have hΛ_pos : ∀ z : C_K, (∀ x, 0 ≤ z x) → 0 ≤ Λ z := by
    intro z hz
    have hpos_t : ∀ t : ℝ, 0 < t → 0 ≤ t⁻¹ * Λ (G u) + Λ z := fun t ht ↦ by
      have hbt := hB u hu (t • z) (fun x ↦ mul_nonneg ht.le (hz x))
      rw [sub_self, mul_zero, zero_add, map_add, map_smul, smul_eq_mul] at hbt
      have h1 := mul_nonneg (inv_pos.mpr ht).le hbt
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1
      exact h1
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * Λ (G u) + Λ z) atTop (𝓝 (Λ z)) := by
      simpa using (tendsto_inv_atTop_zero.mul_const (Λ (G u))).add_const (Λ z)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact hpos_t t ht
  have hlam0_nn : 0 ≤ lam0 := by
    have hpos_r : ∀ r : ℝ, 0 < r → 0 ≤ lam0 + r⁻¹ * Λ oneC := fun r hr ↦ by
      have hmem : (r, oneC) ∈ U_sep :=
        ⟨u, hu, by simp [hr], fun x ↦ by
          change G u x < (1 : ℝ)
          linarith [hfeas x]⟩
      have h1 := (hL _ hmem).le
      rw [hL_split] at h1
      have h2 := mul_nonneg (inv_pos.mpr hr).le h1
      rw [mul_add, mul_left_comm, inv_mul_cancel₀ hr.ne', mul_one] at h2
      exact h2
    have hlim : Tendsto (fun r : ℝ ↦ lam0 + r⁻¹ * Λ oneC) atTop (𝓝 lam0) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Λ oneC))
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact hpos_r r hr
  have hlam0_pos : 0 < lam0 := by
    by_contra hle
    push Not at hle
    have hlam0_eq : lam0 = 0 := le_antisymm hle hlam0_nn
    obtain ⟨v₀, hv₀, hv₀_lt⟩ := hslater
    obtain ⟨δ, hδ, hv₀_bd⟩ := exists_neg_bound_of_lt_zero (G v₀) hv₀_lt
    have hGv0_nn : 0 ≤ Λ (G v₀) := by
      have h := hB v₀ hv₀ 0 (fun _ ↦ le_rfl)
      simpa [hlam0_eq] using h
    have hgap : ∀ x, 0 ≤ (-G v₀ - δ • oneC) x := fun x ↦ by
      change 0 ≤ -(G v₀ x) - δ * (1 : ℝ)
      linarith [hv₀_bd x]
    have hΛ_gap := hΛ_pos (-G v₀ - δ • oneC) hgap
    rw [map_sub, map_neg, map_smul, smul_eq_mul] at hΛ_gap
    have hone_nn : 0 ≤ Λ oneC := hΛ_pos oneC (fun _ ↦ zero_le_one)
    have hone_le : Λ oneC ≤ 0 := by nlinarith
    have hone_eq : Λ oneC = 0 := le_antisymm hone_le hone_nn
    have hΛ_zero : ∀ g : C_K, Λ g = 0 := fun g ↦ by
      have hpos1 := hΛ_pos (‖g‖ • oneC - g) (fun x ↦ by
        change 0 ≤ ‖g‖ * 1 - g x
        rw [mul_one]
        linarith [le_trans (le_abs_self (g x)) (g.norm_coe_le_norm x)])
      have hpos2 := hΛ_pos (‖g‖ • oneC + g) (fun x ↦ by
        change 0 ≤ ‖g‖ * 1 + g x
        rw [mul_one]
        linarith [le_trans (neg_le_abs (g x)) (g.norm_coe_le_norm x)])
      rw [map_sub, map_smul, smul_eq_mul, hone_eq, mul_zero, zero_sub] at hpos1
      rw [map_add, map_smul, smul_eq_mul, hone_eq, mul_zero, zero_add] at hpos2; linarith
    have hL_one : 0 < L (1, oneC) :=
      hL _ ⟨u, hu, by simp, fun x ↦ by change G u x < (1 : ℝ); linarith [hfeas x]⟩
    rw [hL_split, hlam0_eq, hΛ_zero oneC] at hL_one; linarith
  let Λ₁ : StrongDual ℝ C_K := lam0⁻¹ • Λ
  have hΛ₁_pos : ∀ z : C_K, (∀ x, 0 ≤ z x) → 0 ≤ Λ₁ z := fun z hz ↦
    mul_nonneg (inv_pos.mpr hlam0_pos).le (hΛ_pos z hz)
  have hB₁ : ∀ y ∈ K, 0 ≤ (J y - J u) + Λ₁ (G y) := fun y hy ↦ by
    have h := mul_nonneg (inv_pos.mpr hlam0_pos).le (hB y hy 0 (fun _ ↦ le_rfl))
    rw [add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hlam0_pos.ne', one_mul] at h
    exact h
  have hGu_zero : Λ₁ (G u) = 0 := by
    have h1 := hB₁ u hu
    rw [sub_self, zero_add] at h1
    have h2 := hΛ₁_pos (-G u) (fun x ↦ neg_nonneg.mpr (hfeas x))
    rw [map_neg] at h2; linarith
  have hVI : ∀ v ∈ K, 0 ≤ J' (v - u) + Λ₁ (G' (v - u)) := fun v hv ↦ by
    let d := v - u
    let φ : ℝ → ℝ := fun t ↦ J (u + t • d) + Λ₁ (G (u + t • d))
    have hφ0 : φ 0 = J u := by simp [φ, hGu_zero]
    have hφ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 ≤ φ t := fun t ht ↦ by
      have hmem : u + t • d ∈ K := by
        have heq : u + t • d = (1 - t) • u + t • v := by
          dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hK hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hb := hB₁ (u + t • d) hmem
      rw [hφ0]
      dsimp [φ]; linarith
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • d) d 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const d
      simpa only [one_smul] using h1.const_add u
    have hJ_u : HasFDerivAt J J' (u + (0 : ℝ) • d) := by simpa using hJ_fderiv
    have hG_u : HasFDerivAt (fun v ↦ Λ₁ (G v)) (Λ₁.comp G') (u + (0 : ℝ) • d) := by
      rw [zero_smul, add_zero]
      exact Λ₁.hasFDerivAt.comp u hG_fderiv
    have hJ_d : HasDerivAt (fun t : ℝ ↦ J (u + t • d)) (J' d) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hJ_u hline
    have hG_d : HasDerivAt (fun t : ℝ ↦ Λ₁ (G (u + t • d))) (Λ₁ (G' d)) 0 :=
      Λ₁.hasFDerivAt.comp_hasDerivAt 0
        ((show HasFDerivAt G G' (u + (0 : ℝ) • d) by simpa using hG_fderiv).comp_hasDerivAt 0 hline)
    have hφ_d : HasDerivAt φ (J' d + Λ₁ (G' d)) 0 := hJ_d.add hG_d
    have hlim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 (J' d + Λ₁ (G' d))) := by
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hφ_d.hasDerivWithinAt).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ univ \ {0} from
          fun _ ht ↦ ⟨trivial, ne_of_gt ht⟩))
      refine hslope.congr fun t ↦ ?_
      simp [slope_def_field]
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    exact div_nonneg (sub_nonneg.mpr (hφ_nonneg t ⟨ht0.le, ht1.le⟩)) ht0.le
  obtain ⟨μ, hμ_reg, hμ_fin, hμ_rep⟩ := riesz_measure_of_nonneg_dual Λ₁ hΛ₁_pos
  have hcomp : ∫ x, G u x ∂μ = 0 := (hμ_rep (G u)).trans hGu_zero
  have hsupp : μ {x | G u x < 0} = 0 := by
    have hneg_zero : ∫ x, (-G u) x ∂μ = 0 := by
      change ∫ x, -(G u x) ∂μ = 0
      rw [integral_neg, hcomp, neg_zero]
    have hnn : 0 ≤ᵐ[μ] fun x ↦ (-G u) x :=
      Eventually.of_forall fun x ↦ neg_nonneg.mpr (hfeas x)
    have hint : Integrable (fun x ↦ (-G u) x) μ :=
      (-G u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae : (fun x ↦ (-G u) x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hneg_zero
    have hnull : μ {x | (-G u) x ≠ 0} = 0 := ae_iff.mp hae
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    change G u x < 0 at hx
    change -(G u x) ≠ 0; linarith
  exact ⟨μ, hμ_reg, hμ_fin, hcomp, hsupp, fun v hv ↦ by rw [hμ_rep (G' (v - u))]; exact hVI v hv⟩

end AbstractRadonSlater

section Linear1DPointwiseControl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
  (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
  (f₀ : Lp ℝ 2 (intervalMeasure α₀ β₀))

/-- Constant-coefficient 1D Dirichlet bilinear form `∫ (κ_c u' v' + c₀ u v)`. -/
def dirichlet1DForm : BoxH1Zero1D α₀ β₀ →L[ℝ] BoxH1Zero1D α₀ β₀ →L[ℝ] ℝ :=
  ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])

lemma dirichlet1DForm_symm (u v : BoxH1Zero1D α₀ β₀) :
    dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ u v =
      dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ v u :=
  ellipticDirichletForm_symm _ _ _ _ _ _ _ _ _ _ u v

include hαβ in
lemma dirichlet1DForm_isCoercive :
    IsCoercive (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀) :=
  ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])

/-- Weak Dirichlet PDE state `y(u) ∈ BoxH1Zero1D α₀ β₀` solving `-κ_c y'' + c₀ y = f₀ + B u`. -/
def linear1DState (u : U) : BoxH1Zero1D α₀ β₀ :=
  solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm (f₀ + B u)))

omit [CompleteSpace U] in
theorem linear1DState_spec (u : U) (v : BoxH1Zero1D α₀ β₀) :
    dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀
        (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) v =
      ⟪f₀ + B u, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
  have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm (f₀ + B u))) v
  change dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀
      (solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
        (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm (f₀ + B u)))) v = _
  rw [hs, h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α₀ β₀,
    (boxToIntervalL2 α₀ β₀).apply_symm_apply]; rfl

/-- Bounded linear control-to-state sensitivity operator `u ↦ y_lin(u)` (`f₀ = 0`). -/
def linear1DStateOp : U →L[ℝ] BoxH1Zero1D α₀ β₀ :=
  (solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)).comp
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp
      ((boxToIntervalL2 α₀ β₀).symm.toLinearIsometry.toContinuousLinearMap.comp B))

private lemma map_add_eq_zero_add {U W V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V]
    (S : W →ₗ[ℝ] V) (f : W) (B : U →ₗ[ℝ] W) (u : U) :
    S (f + B u) = S (f + B 0) + S (B u) := by
  rw [map_zero B, add_zero, map_add S]

private lemma sub_sub_eq_add_comm_sub {W : Type*} [AddCommGroup W] (a b c : W) :
    a - (b - c) = (c + a) - b := by abel

omit [CompleteSpace U] in
lemma linear1DState_eq_add (u : U) :
    linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u =
      linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0 +
        linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u :=
  map_add_eq_zero_add
    (((solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
        (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)).toLinearMap).comp
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).toLinearMap.comp
        (boxToIntervalL2 α₀ β₀).symm.toLinearMap))
    f₀ B.toLinearMap u

/-- Admissible control set subject to the pointwise continuous upper state constraint
`y(u)(x) ≤ ψ(x)` everywhere on `[α₀, β₀]`. -/
def upperPointwiseAdmissible (K : Set U) (ψ : Icc α₀ β₀ →ᵇ ℝ) : Set U :=
  {u ∈ K | ∀ x : Icc α₀ β₀, h1ZeroToBCF α₀ β₀ hαβ.le
    (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x ≤ ψ x}

omit [CompleteSpace U] in
lemma convex_upperPointwiseAdmissible {K : Set U} (hK : Convex ℝ K) (ψ : Icc α₀ β₀ →ᵇ ℝ) :
    Convex ℝ (upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ) := by
  intro u hu v hv a b ha hb hab
  refine ⟨hK hu.1 hv.1 ha hb hab, fun x ↦ ?_⟩
  have haff : ∀ w : U, h1ZeroToBCF α₀ β₀ hαβ.le
      (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ w) x =
      h1ZeroToBCF α₀ β₀ hαβ.le (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0) x +
      h1ZeroToBCF α₀ β₀ hαβ.le (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B w) x := fun w ↦ by
    rw [linear1DState_eq_add, map_add, BoundedContinuousFunction.add_apply]
  have hu_le := hu.2 x
  have hv_le := hv.2 x
  rw [haff (a • u + b • v), map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [haff u] at hu_le
  rw [haff v] at hv_le
  have h0 : (a + b) * h1ZeroToBCF α₀ β₀ hαβ.le
      (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0) x =
      h1ZeroToBCF α₀ β₀ hαβ.le (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0) x := by
    rw [hab, one_mul]
  have hstep1 := mul_le_mul_of_nonneg_left hu_le ha
  have hstep2 := mul_le_mul_of_nonneg_left hv_le hb
  linarith [hstep1, hstep2, h0, show a * ψ x + b * ψ x = ψ x by rw [← add_mul, hab, one_mul]]

omit [CompleteSpace U] in
lemma isClosed_upperPointwiseAdmissible {K : Set U} (hK : IsClosed K) (ψ : Icc α₀ β₀ →ᵇ ℝ) :
    IsClosed (upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ) := by
  have heq : upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ =
      K ∩ ⋂ x : Icc α₀ β₀, {u : U | h1ZeroToBCF α₀ β₀ hαβ.le
        (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x ≤ ψ x} := by
    ext u
    simp [upperPointwiseAdmissible, mem_iInter]
  rw [heq]
  refine hK.inter (isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const)
  have hcont_st : Continuous (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀) := by
    have he : linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ = fun u ↦
        linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0 +
          linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u :=
      funext (linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀)
    rw [he]
    exact continuous_const.add (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).continuous
  exact (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    ((h1ZeroToBCF α₀ β₀ hαβ.le).continuous.comp hcont_st)

variable (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ)

/-- Physical `L²(α₀, β₀)` tracking cost for the linear 1D Dirichlet PDE. -/
def linear1DObjective (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
      (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) - yd‖ ^ 2 +
    reg / 2 * ‖u‖ ^ 2

/-- **Existence and uniqueness of pointwise state-constrained linear Dirichlet optimal
controls** over arbitrary nonempty closed convex Hilbert control sets `K ⊆ U`. -/
@[main_result, folklore]
theorem existsUnique_linear1D_pointwise_optimal_control {K : Set U}
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (ψ : Icc α₀ β₀ →ᵇ ℝ)
    (hne : (upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ).Nonempty)
    (hreg : 0 < reg) :
    ∃! u, u ∈ upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ ∧
      IsMinOn (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg)
        (upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ) u := by
  let S_op := (h1ZeroVal1D α₀ β₀).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
  let z_shift := yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)
  have hfun : linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg =
      trackingObjective S_op z_shift reg := by
    ext u
    dsimp [linear1DObjective, trackingObjective, S_op, z_shift]
    rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u, map_add]
    congr 2; abel
  rw [hfun]
  exact existsUnique_tracking_minimizer S_op z_shift reg
    (convex_upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ hconv ψ)
    (isClosed_upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ hclosed ψ)
    hne hreg

/-- Continuous linear functional `v ↦ ∫ v dμ` pairing `BoxH1Zero1D α₀ β₀` with a finite Borel
measure `μ` on `[α₀, β₀]`. -/
def evalMeasCLM (μ : Measure (Icc α₀ β₀)) [IsFiniteMeasure μ] :
    StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x : Icc α₀ β₀, h1ZeroToBCF α₀ β₀ hαβ.le v x ∂μ
      map_add' := fun v₁ v₂ ↦ by
        have hi₁ : Integrable (fun x : Icc α₀ β₀ ↦ h1ZeroToBCF α₀ β₀ hαβ.le v₁ x) μ :=
          (h1ZeroToBCF α₀ β₀ hαβ.le v₁).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi₂ : Integrable (fun x : Icc α₀ β₀ ↦ h1ZeroToBCF α₀ β₀ hαβ.le v₂ x) μ :=
          (h1ZeroToBCF α₀ β₀ hαβ.le v₂).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [map_add, BoundedContinuousFunction.add_apply] using integral_add hi₁ hi₂
      map_smul' := fun c v ↦ by
        simpa [map_smul, BoundedContinuousFunction.smul_apply] using
          integral_smul c (fun x : Icc α₀ β₀ ↦ h1ZeroToBCF α₀ β₀ hαβ.le v x) }
    ((μ univ).toReal * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖) fun v ↦ by
      have hint : Integrable (fun x : Icc α₀ β₀ ↦ h1ZeroToBCF α₀ β₀ hαβ.le v x) μ :=
        (h1ZeroToBCF α₀ β₀ hαβ.le v).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ‖∫ x : Icc α₀ β₀, h1ZeroToBCF α₀ β₀ hαβ.le v x ∂μ‖
          ≤ ∫ x : Icc α₀ β₀, ‖h1ZeroToBCF α₀ β₀ hαβ.le v x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Icc α₀ β₀, ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ * ‖v‖ ∂μ := by
            refine integral_mono hint.norm (integrable_const _) fun x ↦ ?_
            exact ((h1ZeroToBCF α₀ β₀ hαβ.le v).norm_coe_le_norm x).trans
              ((h1ZeroToBCF α₀ β₀ hαβ.le).le_opNorm v)
        _ = (μ univ).toReal * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ * ‖v‖ := by
            simp [integral_const, smul_eq_mul, Measure.real]; ring

private lemma h1ZeroToBCF_coe (v : BoxH1Zero1D α₀ β₀) (x : Icc α₀ β₀) :
    h1ZeroToBCF α₀ β₀ hαβ.le v x = contRep1D α₀ β₀ v x.1 := rfl

private lemma hasFDerivAt_half_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖f z‖ ^ 2) ((innerSL ℝ (f x)).comp f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hfo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  have hdiff : ∀ h : E, (1 / 2 : ℝ) * ‖f (x + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖f x‖ ^ 2 -
      ⟪f x, f' h⟫_ℝ = ⟪f x, f (x + h) - f x - f' h⟫_ℝ +
        (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2 := fun h ↦ by
    have heq : f (x + h) = f x + (f (x + h) - f x) := by abel
    have hns : ‖f (x + h)‖ ^ 2 = ‖f x‖ ^ 2 + 2 * ⟪f x, f (x + h) - f x⟫_ℝ +
        ‖f (x + h) - f x‖ ^ 2 := by
      conv_lhs => rw [heq]
      exact norm_add_sq_real (f x) (f (x + h) - f x)
    have hlin : ⟪f x, f (x + h) - f x - f' h⟫_ℝ =
        ⟪f x, f (x + h) - f x⟫_ℝ - ⟪f x, f' h⟫_ℝ := inner_sub_right _ _ _; linarith
  have h1 : (fun h : E ↦ ⟪f x, f (x + h) - f x - f' h⟫_ℝ) =o[𝓝 0] (fun h : E ↦ h) := by
    refine (Asymptotics.IsBigO.of_bound ‖f x‖ ?_).trans_isLittleO hfo
    filter_upwards with h
    exact (norm_inner_le_norm (f x) (f (x + h) - f x - f' h))
  have h2 : (fun h : E ↦ (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2) =o[𝓝 0] (fun h : E ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrem := Asymptotics.isLittleO_iff.mp hfo one_pos
    have hsm : ∀ᶠ h : E in 𝓝 0, ‖f (x + h) - f x‖ ≤ 2 * c / (‖f'‖ + 1) := by
      have ht : Tendsto (fun h : E ↦ f (x + h) - f x) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun h : E ↦ x + h) := continuous_const.add continuous_id
        have hadd : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
          simpa using hc.tendsto (0 : E)
        simpa using (hf.continuousAt.tendsto.comp hadd).sub_const (f x)
      filter_upwards [Metric.tendsto_nhds.mp ht (2 * c / (‖f'‖ + 1)) (by positivity)] with h hh
      exact (by simpa [dist_eq_norm] using hh.le)
    filter_upwards [hrem, hsm] with h hr hs
    have htri : ‖f (x + h) - f x‖ ≤ (‖f'‖ + 1) * ‖h‖ := by
      have h1 := norm_le_norm_sub_add (f (x + h) - f x) (f' h)
      have h2 := f'.le_opNorm h
      rw [one_mul] at hr; linarith
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2)]
    calc (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2
        = (1 / 2 : ℝ) * ‖f (x + h) - f x‖ * ‖f (x + h) - f x‖ := by ring
      _ ≤ (1 / 2 : ℝ) * (2 * c / (‖f'‖ + 1)) * ((‖f'‖ + 1) * ‖h‖) := by
          refine mul_le_mul ?_ htri (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = c * ‖h‖ := by field_simp
  refine (h1.add h2).congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  change ⟪f x, f (x + h) - f x - f' h⟫_ℝ + (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2 =
    (1 / 2 : ℝ) * ‖f (x + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖f x‖ ^ 2 - ⟪f x, f' h⟫_ℝ
  exact (hdiff h).symm

/-- Concrete `H¹₀(α₀, β₀)` Radon-measure adjoint state solving
`a(p, v) = ⟪y - yd, v⟫_{L²} + ∫_{[α₀, β₀]} v dμ`. -/
def linear1DRadonAdjoint (y : BoxH1Zero1D α₀ β₀)
    (μ : Measure (Icc α₀ β₀)) [IsFiniteMeasure μ] : BoxH1Zero1D α₀ β₀ :=
  solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalMeasCLM α₀ β₀ hαβ μ)

omit [CompleteSpace U] in
theorem linear1DRadonAdjoint_spec (y : BoxH1Zero1D α₀ β₀)
    (μ : Measure (Icc α₀ β₀)) [IsFiniteMeasure μ] (v : BoxH1Zero1D α₀ β₀) :
    dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀
        (linear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y μ) v =
      ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
        ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ v x.1 ∂μ := by
  have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalMeasCLM α₀ β₀ hαβ μ) v
  have hlin_eq : linear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y μ =
      solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
        (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀)
          ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalMeasCLM α₀ β₀ hαβ μ) :=
    rfl
  rw [hlin_eq, hs, _root_.add_apply, h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α₀ β₀,
    (boxToIntervalL2 α₀ β₀).apply_symm_apply]
  congr 1

private lemma dual_tracking_apply {U W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : U →L[ℝ] W) (w : W) (reg : ℝ) (u d : U) :
    ((innerSL ℝ w).comp S + reg • innerSL ℝ u) d = ⟪w, S d⟫_ℝ + reg * ⟪u, d⟫_ℝ := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul]

private lemma linear1DObjective_eq_tracking {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (f₀ yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ) :
    linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg =
      trackingObjective
        ((h1ZeroVal1D α₀ β₀).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B))
        (yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)) reg := by
  ext v
  dsimp only [linear1DObjective, trackingObjective, ContinuousLinearMap.comp_apply]
  rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v, map_add]
  congr 2; abel

omit [CompleteSpace U] in
/-- **Casas / Mackenroth Radon-measure KKT system for pointwise state-constrained
linear Dirichlet PDEs**: under Slater strict feasibility `∃ v₀ ∈ K, ∀ x, y(v₀)(x) < ψ(x)`,
any minimizer `u*` admits a finite regular Borel measure `μ : Measure (Icc α₀ β₀)` and
an adjoint state `p ∈ BoxH1Zero1D α₀ β₀` solving the Radon-measure adjoint PDE, satisfying
complementary slackness on `{y(u*) < ψ}` and the gradient variational inequality. This
statement differs from [casasm1986] Theorem 5.2 by specializing to the 1D constant-coefficient
Dirichlet PDE on `BoxH1Zero1D α₀ β₀` with continuous representative `contRep1D`. -/
@[main_result, cite casasm1986 "Theorem 5.2, linear pointwise state-constrained PDE optimality"
  (relation := specializes)]
theorem exists_linear1D_pointwise_radon_kkt {K : Set U}
    (hconv : Convex ℝ K) (hreg : 0 ≤ reg) (ψ : Icc α₀ β₀ →ᵇ ℝ) {u : U}
    (hu : u ∈ upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ)
    (hmin : IsMinOn (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg)
      (upperPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ) u)
    (hslater : ∃ v₀ ∈ K, ∀ x : Icc α₀ β₀,
      contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v₀) x.1 < ψ x) :
    ∃ (μ : Measure (Icc α₀ β₀)) (_ : μ.Regular) (hμf : IsFiniteMeasure μ),
      let y := linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u
      let p := @linear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y μ hμf
      (∫ x : Icc α₀ β₀, (contRep1D α₀ β₀ y x.1 - ψ x) ∂μ = 0) ∧
      μ {x : Icc α₀ β₀ | contRep1D α₀ β₀ y x.1 < ψ x} = 0 ∧
      (∀ v : BoxH1Zero1D α₀ β₀, dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p v =
        ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
          ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ v x.1 ∂μ) ∧
      (∀ v ∈ K, 0 ≤ ⟪B (v - u), h1ZeroVal1D α₀ β₀ p⟫_ℝ + reg * ⟪u, v - u⟫_ℝ) := by
  let S_op := (h1ZeroVal1D α₀ β₀).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
  let z_shift := yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)
  have hfun : linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg =
      trackingObjective S_op z_shift reg :=
    linear1DObjective_eq_tracking α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg
  have hJ_conv : ConvexOn ℝ K (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg) := by
    rw [hfun]
    have h1 : ConvexOn ℝ univ (fun w : Lp ℝ 2 (intervalMeasure α₀ β₀) ↦ ‖w‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    have h2 := h1.comp_affineMap (S_op.toLinearMap.toAffineMap - AffineMap.const ℝ U z_shift)
    have h3 : ConvexOn ℝ univ (fun w : U ↦ ‖w‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    have hu_conv := (h2.smul (c := (1 / 2 : ℝ)) (by norm_num)).add
      (h3.smul (c := reg / 2) (div_nonneg hreg (by norm_num)))
    exact hu_conv.subset (subset_univ K) hconv
  let G : U → (Icc α₀ β₀ →ᵇ ℝ) := fun v ↦
    h1ZeroToBCF α₀ β₀ hαβ.le (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v) - ψ
  let G' : U →L[ℝ] (Icc α₀ β₀ →ᵇ ℝ) :=
    (h1ZeroToBCF α₀ β₀ hαβ.le).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
  have hG_eq : ∀ v : U, G v = G 0 + G' v := fun v ↦ by
    dsimp [G, G']
    rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v, map_add]
    rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0, map_zero, add_zero]; abel
  have hG_conv : ∀ x : Icc α₀ β₀, ConvexOn ℝ K (fun v ↦ G v x) := fun x ↦ by
    refine ⟨hconv, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
    dsimp only
    rw [hG_eq (a • v₁ + b • v₂), hG_eq v₁, hG_eq v₂, map_add, map_smul, map_smul]
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]
    have h1 : a * G 0 x + b * G 0 x = G 0 x := by rw [← add_mul, hab, one_mul]
    linarith
  have hG_fderiv : HasFDerivAt G G' u := by
    have he : G = fun v ↦ G 0 + G' v := funext hG_eq
    rw [he]
    exact G'.hasFDerivAt.const_add (G 0)
  let obs_u := S_op u - z_shift
  let J' : StrongDual ℝ U :=
    (innerSL ℝ obs_u).comp S_op + reg • innerSL ℝ u
  have hJ_fderiv : HasFDerivAt (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg) J' u := by
    rw [hfun]
    have hobs : HasFDerivAt (fun v ↦ S_op v - z_shift) S_op u :=
      S_op.hasFDerivAt.sub_const z_shift
    have h1 := hasFDerivAt_half_norm_sq hobs
    have h2 := (hasFDerivAt_half_norm_sq (hasFDerivAt_id u)).const_mul reg
    have hsum := h1.add h2
    have hfe : (fun v ↦ (1 / 2 : ℝ) * ‖S_op v - z_shift‖ ^ 2 + reg * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        trackingObjective S_op z_shift reg := funext fun v ↦ by
      dsimp [trackingObjective]; ring
    change HasFDerivAt (trackingObjective S_op z_shift reg) J' u
    rw [← hfe]
    refine hsum.congr_fderiv ?_
    ext h
    simp [J', obs_u, _root_.add_apply, _root_.smul_apply]
  let : CompactSpace (Icc α₀ β₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc α₀ β₀) := ⟨⟨α₀, left_mem_Icc.mpr hαβ.le⟩⟩
  obtain ⟨μ, hμr, hμf, hcomp, hsupp, hVI⟩ :=
    exists_radonMultiplier_slater (U := U) (X := Icc α₀ β₀) hconv hJ_conv hG_conv
      hJ_fderiv hG_fderiv hu.1 (fun x ↦ sub_nonpos.mpr (hu.2 x))
      (fun v hv ↦ hmin ⟨hv.1, fun x ↦ sub_nonpos.mp (hv.2 x)⟩)
      (by rcases hslater with ⟨v₀, hv₀, hsl⟩; exact ⟨v₀, hv₀, fun x ↦ sub_neg.mpr (hsl x)⟩)
  refine ⟨μ, hμr, hμf, ?_, ?_, ?_, ?_⟩
  · have he : (fun x : Icc α₀ β₀ ↦ contRep1D α₀ β₀
        (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x.1 - ψ x) = fun x ↦ G u x := by
      funext x; dsimp [G]; rw [h1ZeroToBCF_coe α₀ β₀ hαβ]
    rw [he]; exact hcomp
  · have hset : {x : Icc α₀ β₀ | contRep1D α₀ β₀
        (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x.1 < ψ x} =
        {x : Icc α₀ β₀ | G u x < 0} := by
      ext x
      change contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x.1 < ψ x ↔
        (h1ZeroToBCF α₀ β₀ hαβ.le (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u)) x - ψ x < 0
      rw [h1ZeroToBCF_coe α₀ β₀ hαβ, sub_lt_zero]
    rw [hset]; exact hsupp
  · exact linear1DRadonAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd _ μ
  · intro v hv
    have hvi := hVI v hv
    let d := v - u
    let dy := linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B d
    let y := linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u
    let p := linear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y μ
    have hadj := linear1DRadonAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y μ dy
    have hsymm : dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p dy =
        dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ dy p :=
      dirichlet1DForm_symm α₀ β₀ κ_c c₀ hκ hc₀ p dy
    have hdy_eq : dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ dy p =
        ⟪B d, h1ZeroVal1D α₀ β₀ p⟫_ℝ := by
      have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
        (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm (B d))) p
      change dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ dy p = _ at hs
      rw [hs, h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α₀ β₀,
        (boxToIntervalL2 α₀ β₀).apply_symm_apply]
      rfl
    have hJ'_eq : J' d = ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ dy⟫_ℝ +
        reg * ⟪u, d⟫_ℝ := by
      have hobs_eq : obs_u = h1ZeroVal1D α₀ β₀ y - yd := by
        change h1ZeroVal1D α₀ β₀ (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u) -
          (yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)) =
          h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) - yd
        rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u, map_add]
        exact sub_sub_eq_add_comm_sub _ _ _
      have hJ'_raw : J' d = ⟪obs_u, S_op d⟫_ℝ + reg * ⟪u, d⟫_ℝ :=
        dual_tracking_apply S_op obs_u reg u d
      rw [hJ'_raw, hobs_eq]
      rfl
    have hpair : J' d + ∫ x : Icc α₀ β₀, (G' d) x ∂μ =
        ⟪B d, h1ZeroVal1D α₀ β₀ p⟫_ℝ + reg * ⟪u, d⟫_ℝ := by
      have hint_eq : ∫ x : Icc α₀ β₀, (G' d) x ∂μ =
          ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ dy x.1 ∂μ := rfl
      rw [hint_eq, hJ'_eq]
      linarith [hadj, hsymm, hdy_eq]
    exact hpair ▸ hvi

end Linear1DPointwiseControl

section BilateralLinear1DPointwiseControl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
  (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
  (f₀ yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ)

/-- Admissible control set for bilateral pointwise state constraints `ψ₁ ≤ y(u) ≤ ψ₂`. -/
def bilateralPointwiseAdmissible (K : Set U) (ψ₁ ψ₂ : Icc α₀ β₀ →ᵇ ℝ) : Set U :=
  {u ∈ K | ∀ x : Icc α₀ β₀,
    ψ₁ x ≤ contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x.1 ∧
    contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) x.1 ≤ ψ₂ x}

omit [CompleteSpace U] in
private lemma mem_bilateral_iff (K : Set U) (ψ₁ ψ₂ : Icc α₀ β₀ →ᵇ ℝ) (u : U) :
    u ∈ bilateralPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ₁ ψ₂ ↔
      u ∈ K ∧ ∀ p : Bool × Icc α₀ β₀,
        (if p.1 then h1ZeroToBCF α₀ β₀ hαβ.le
            (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) p.2 - ψ₂ p.2
          else ψ₁ p.2 - h1ZeroToBCF α₀ β₀ hαβ.le
            (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) p.2) ≤ 0 := by
  constructor
  · rintro ⟨huK, hbd⟩
    refine ⟨huK, fun ⟨b, x⟩ ↦ ?_⟩
    rcases b with _ | _
    · exact sub_nonpos.mpr (hbd x).1
    · exact sub_nonpos.mpr (hbd x).2
  · rintro ⟨huK, hbd⟩
    refine ⟨huK, fun x ↦ ⟨sub_nonpos.mp (hbd (false, x)), sub_nonpos.mp (hbd (true, x))⟩⟩

/-- Signed-copy embedding `g ↦ (fun (b, x) ↦ if b then g x else -g x)` into
`C(Bool × [α₀, β₀])`. -/
def toProdBCF (α₀ β₀ : ℝ) : (Icc α₀ β₀ →ᵇ ℝ) →L[ℝ] (Bool × Icc α₀ β₀ →ᵇ ℝ) :=
  let toFun : (Icc α₀ β₀ →ᵇ ℝ) → (Bool × Icc α₀ β₀ →ᵇ ℝ) := fun g ↦
    { toFun := fun p ↦ if p.1 then g p.2 else -g p.2
      continuous_toFun := continuous_prod_of_discrete_left.mpr fun b ↦ by
        cases b
        · exact continuous_neg.comp g.continuous
        · exact g.continuous
      map_bounded' := ⟨2 * ‖g‖, fun p q ↦ by
        have hp : |if p.1 then g p.2 else -g p.2| ≤ ‖g‖ := by
          cases p.1 <;> simpa [Real.norm_eq_abs] using g.norm_coe_le_norm p.2
        have hq : |if q.1 then g q.2 else -g q.2| ≤ ‖g‖ := by
          cases q.1 <;> simpa [Real.norm_eq_abs] using g.norm_coe_le_norm q.2
        rw [Real.dist_eq]
        linarith [abs_sub (if p.1 then g p.2 else -g p.2) (if q.1 then g q.2 else -g q.2)]⟩ }
  { toFun := toFun
    map_add' := fun g₁ g₂ ↦ by
      ext ⟨b, x⟩
      change (if b then g₁ x + g₂ x else -(g₁ x + g₂ x)) =
        (if b then g₁ x else -g₁ x) + (if b then g₂ x else -g₂ x)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    map_smul' := fun c g ↦ by
      ext ⟨b, x⟩
      change (if b then c * g x else -(c * g x)) = c * (if b then g x else -g x)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    cont := (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
      rintro ⟨b, x⟩
      change ‖(if b then g₁ x else -g₁ x) - (if b then g₂ x else -g₂ x)‖ ≤ ‖g₁ - g₂‖
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [show -g₁ x - -g₂ x = -(g₁ x - g₂ x) by ring, norm_neg]
        exact (g₁ - g₂).norm_coe_le_norm x
      · exact (g₁ - g₂).norm_coe_le_norm x).continuous }

/-- Continuous linear functional pairing `BoxH1Zero1D α₀ β₀` with a finite Borel measure `M`
on `Bool × [α₀, β₀]` (encoding upper and lower signed Radon multipliers). -/
def evalBilateralMeasCLM (α₀ β₀ : ℝ) (hαβ : α₀ < β₀)
    (M : Measure (Bool × Icc α₀ β₀)) [IsFiniteMeasure M] :
    StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x : Bool × Icc α₀ β₀,
        toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v) x ∂M
      map_add' := fun v₁ v₂ ↦ by
        have hi₁ : Integrable (fun x : Bool × Icc α₀ β₀ ↦
            toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v₁) x) M :=
          (toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v₁)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi₂ : Integrable (fun x : Bool × Icc α₀ β₀ ↦
            toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v₂) x) M :=
          (toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v₂)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [map_add, BoundedContinuousFunction.add_apply] using integral_add hi₁ hi₂
      map_smul' := fun c v ↦ by
        simpa [map_smul, BoundedContinuousFunction.smul_apply] using integral_smul c
          (fun x : Bool × Icc α₀ β₀ ↦ toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v) x) }
    ((M univ).toReal * ‖toProdBCF α₀ β₀‖ * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖) fun v ↦ by
      have hint : Integrable (fun x : Bool × Icc α₀ β₀ ↦
          toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v) x) M :=
        (toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ‖∫ x : Bool × Icc α₀ β₀, toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v) x ∂M‖
          ≤ ∫ x : Bool × Icc α₀ β₀, ‖toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v) x‖ ∂M :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Bool × Icc α₀ β₀,
              ‖toProdBCF α₀ β₀‖ * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ * ‖v‖ ∂M := by
            refine integral_mono hint.norm (integrable_const _) fun x ↦ ?_
            have h1 := (toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v)).norm_coe_le_norm x
            have h2 := (toProdBCF α₀ β₀).le_opNorm (h1ZeroToBCF α₀ β₀ hαβ.le v)
            have h3 := (h1ZeroToBCF α₀ β₀ hαβ.le).le_opNorm v
            nlinarith [norm_nonneg (toProdBCF α₀ β₀), h1, h2, h3]
        _ = (M univ).toReal * (‖toProdBCF α₀ β₀‖ * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ * ‖v‖) := by
            simp [integral_const, smul_eq_mul, Measure.real]
        _ = (M univ).toReal * ‖toProdBCF α₀ β₀‖ * ‖h1ZeroToBCF α₀ β₀ hαβ.le‖ * ‖v‖ := by ring

private lemma bilateral_adjoint_spec
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (y : BoxH1Zero1D α₀ β₀)
    (M : Measure (Bool × Icc α₀ β₀)) [IsFiniteMeasure M] :
    let evalM := evalBilateralMeasCLM α₀ β₀ hαβ M
    let p := solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
      (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀)
        ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalM)
    ∀ v : BoxH1Zero1D α₀ β₀, dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p v =
      ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
        ∫ x : Bool × Icc α₀ β₀,
          (if x.1 then contRep1D α₀ β₀ v x.2.1 else -contRep1D α₀ β₀ v x.2.1) ∂M := by
  intro evalM p v
  have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalM) v
  have hdual := h1ZeroL2Dual_apply (const1 α₀) (const1 β₀)
    ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) v
  have hip : ⟪(boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd),
      h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ =
      ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    rw [← boxToIntervalL2_inner α₀ β₀, (boxToIntervalL2 α₀ β₀).apply_symm_apply]
    rfl
  have hev : evalM v = ∫ x : Bool × Icc α₀ β₀,
      (if x.1 then contRep1D α₀ β₀ v x.2.1 else -contRep1D α₀ β₀ v x.2.1) ∂M :=
    integral_congr_ae (Eventually.of_forall fun ⟨b, x⟩ ↦ by
      change (if b then h1ZeroToBCF α₀ β₀ hαβ.le v x
        else -h1ZeroToBCF α₀ β₀ hαβ.le v x) = _
      rw [h1ZeroToBCF_coe α₀ β₀ hαβ])
  calc dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p v
      = (h1ZeroL2Dual (const1 α₀) (const1 β₀)
          ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalM) v := hs
    _ = h1ZeroL2Dual (const1 α₀) (const1 β₀)
          ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) v + evalM v := rfl
    _ = ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
          ∫ x : Bool × Icc α₀ β₀,
            (if x.1 then contRep1D α₀ β₀ v x.2.1 else -contRep1D α₀ β₀ v x.2.1) ∂M := by
        rw [hdual, hip, hev]

private lemma dirichlet1DForm_stateOp_eq {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀)) (d : U) (q : BoxH1Zero1D α₀ β₀) :
    dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀
      (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B d) q =
      ⟪B d, h1ZeroVal1D α₀ β₀ q⟫_ℝ := by
  have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm (B d))) q
  have hdual := h1ZeroL2Dual_apply (const1 α₀) (const1 β₀)
    ((boxToIntervalL2 α₀ β₀).symm (B d)) q
  have hip : ⟪(boxToIntervalL2 α₀ β₀).symm (B d),
      h1ZeroVal (const1 α₀) (const1 β₀) q⟫_ℝ = ⟪B d, h1ZeroVal1D α₀ β₀ q⟫_ℝ := by
    rw [← boxToIntervalL2_inner α₀ β₀, (boxToIntervalL2 α₀ β₀).apply_symm_apply]
    rfl
  exact hs.trans (hdual.trans hip)

private lemma bilateral_kkt_vi_step {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (f₀ yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ) (u v : U)
    (M : Measure (Bool × Icc α₀ β₀)) [IsFiniteMeasure M]
    (p : BoxH1Zero1D α₀ β₀)
    (hp_spec : ∀ w : BoxH1Zero1D α₀ β₀,
      dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p w =
        ⟪h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) - yd,
          h1ZeroVal1D α₀ β₀ w⟫_ℝ + evalBilateralMeasCLM α₀ β₀ hαβ M w)
    (hvi : 0 ≤ ⟪h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) - yd,
        h1ZeroVal1D α₀ β₀ (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u))⟫_ℝ +
      reg * ⟪u, v - u⟫_ℝ +
      evalBilateralMeasCLM α₀ β₀ hαβ M (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u))) :
    0 ≤ ⟪B (v - u), h1ZeroVal1D α₀ β₀ p⟫_ℝ + reg * ⟪u, v - u⟫_ℝ := by
  let dy := linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u)
  have h1 := hp_spec dy
  have h2 := dirichlet1DForm_symm α₀ β₀ κ_c c₀ hκ hc₀ p dy
  have h3 := dirichlet1DForm_stateOp_eq α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u) p
  linarith

private lemma bilateral_obs_eq {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))
    (f₀ yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (u : U) :
    h1ZeroVal1D α₀ β₀ (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u) -
      (yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)) =
      h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u) - yd := by
  have hst := linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u
  rw [hst, map_add]
  exact sub_sub_eq_add_comm_sub _ _ _

private lemma evalBilateralMeasCLM_apply_eq (α₀ β₀ : ℝ) (hαβ : α₀ < β₀)
    (M : Measure (Bool × Icc α₀ β₀)) [IsFiniteMeasure M] (v : BoxH1Zero1D α₀ β₀) :
    evalBilateralMeasCLM α₀ β₀ hαβ M v =
      ∫ p : Bool × Icc α₀ β₀,
        (toProdBCF α₀ β₀ (h1ZeroToBCF α₀ β₀ hαβ.le v)) p ∂M := rfl

omit [CompleteSpace U] in
/-- **Bilateral pointwise state-constrained linear Dirichlet Casas–Mackenroth KKT system**:
for `ψ₁ ≤ y(u) ≤ ψ₂`, strict bilateral Slater constructs two regular finite Borel measures
`μ₊, μ₋ : Measure (Icc α₀ β₀)` supported on `{y = ψ₂}` and `{y = ψ₁}` respectively, and
an adjoint state `p` with signed measure forcing `dμ₊ - dμ₋`. This statement differs from
[casasm1986] Theorem 5.2 by encoding the two-sided constraint as a single positive Radon measure
`M` on `Bool × Icc α₀ β₀` and specializing to the 1D Dirichlet PDE on `BoxH1Zero1D α₀ β₀`. -/
@[main_result, cite casasm1986 "Theorem 5.2, bilateral state-constrained signed Radon adjoint"
  (relation := specializes)]
theorem exists_linear1D_bilateral_radon_kkt {K : Set U}
    (hconv : Convex ℝ K) (hreg : 0 ≤ reg) (ψ₁ ψ₂ : Icc α₀ β₀ →ᵇ ℝ) {u : U}
    (hu : u ∈ bilateralPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ₁ ψ₂)
    (hmin : IsMinOn (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg)
      (bilateralPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ K ψ₁ ψ₂) u)
    (hslater : ∃ v₀ ∈ K, ∀ x : Icc α₀ β₀,
      ψ₁ x < contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v₀) x.1 ∧
      contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v₀) x.1 < ψ₂ x) :
    ∃ (M : Measure (Bool × Icc α₀ β₀)), M.Regular ∧ IsFiniteMeasure M ∧
      let y := linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u
      (M {p : Bool × Icc α₀ β₀ | if p.1 then contRep1D α₀ β₀ y p.2.1 < ψ₂ p.2
        else ψ₁ p.2 < contRep1D α₀ β₀ y p.2.1} = 0) ∧
      ∃ p : BoxH1Zero1D α₀ β₀,
        (∀ v : BoxH1Zero1D α₀ β₀, dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀ p v =
          ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
            ∫ x : Bool × Icc α₀ β₀,
              (if x.1 then contRep1D α₀ β₀ v x.2.1 else -contRep1D α₀ β₀ v x.2.1) ∂M) ∧
        (∀ v ∈ K, 0 ≤ ⟪B (v - u), h1ZeroVal1D α₀ β₀ p⟫_ℝ + reg * ⟪u, v - u⟫_ℝ) := by
  let : CompactSpace (Icc α₀ β₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc α₀ β₀) := ⟨⟨α₀, left_mem_Icc.mpr hαβ.le⟩⟩
  let S_op := (h1ZeroVal1D α₀ β₀).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
  let z_shift := yd - h1ZeroVal1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0)
  have hfun : linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg =
      trackingObjective S_op z_shift reg :=
    linear1DObjective_eq_tracking α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg
  have hJ_conv : ConvexOn ℝ K (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg) := by
    rw [hfun]
    have h1 : ConvexOn ℝ univ (fun w : Lp ℝ 2 (intervalMeasure α₀ β₀) ↦ ‖w‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    have h2 := h1.comp_affineMap (S_op.toLinearMap.toAffineMap - AffineMap.const ℝ U z_shift)
    have h3 : ConvexOn ℝ univ (fun w : U ↦ ‖w‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    exact ((h2.smul (c := (1 / 2 : ℝ)) (by norm_num)).add
      (h3.smul (c := reg / 2) (div_nonneg hreg (by norm_num)))).subset (subset_univ K) hconv
  let ψProd : Bool × Icc α₀ β₀ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p : Bool × Icc α₀ β₀ ↦ if p.1 then ψ₂ p.2 else -ψ₁ p.2,
      continuous_prod_of_discrete_left.mpr fun b ↦ by
        cases b
        · exact ψ₁.continuous.neg
        · exact ψ₂.continuous⟩
  let G : U → (Bool × Icc α₀ β₀ →ᵇ ℝ) := fun v ↦
    toProdBCF α₀ β₀
      (h1ZeroToBCF α₀ β₀ hαβ.le (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v)) - ψProd
  let G' : U →L[ℝ] (Bool × Icc α₀ β₀ →ᵇ ℝ) :=
    (toProdBCF α₀ β₀).comp
      ((h1ZeroToBCF α₀ β₀ hαβ.le).comp (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B))
  have hG_eq : ∀ v : U, G v = G 0 + G' v := fun v ↦ by
    dsimp [G, G']
    rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v, map_add, map_add]
    rw [linear1DState_eq_add α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ 0, map_zero, add_zero]; abel
  have hG_conv : ∀ p : Bool × Icc α₀ β₀, ConvexOn ℝ K (fun v ↦ G v p) := fun p ↦ by
    refine ⟨hconv, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
    dsimp only
    rw [hG_eq (a • v₁ + b • v₂), hG_eq v₁, hG_eq v₂, map_add, map_smul, map_smul]
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]
    have h1 : a * G 0 p + b * G 0 p = G 0 p := by rw [← add_mul, hab, one_mul]
    linarith
  have hG_fderiv : HasFDerivAt G G' u := by
    have he : G = fun v ↦ G 0 + G' v := funext hG_eq
    rw [he]
    exact G'.hasFDerivAt.const_add (G 0)
  let obs_u := S_op u - z_shift
  let J' : StrongDual ℝ U := (innerSL ℝ obs_u).comp S_op + reg • innerSL ℝ u
  have hJ_fderiv : HasFDerivAt (linear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg) J' u := by
    rw [hfun]
    have hobs : HasFDerivAt (fun v ↦ S_op v - z_shift) S_op u :=
      S_op.hasFDerivAt.sub_const z_shift
    have hsum := (hasFDerivAt_half_norm_sq hobs).add
      ((hasFDerivAt_half_norm_sq (hasFDerivAt_id u)).const_mul reg)
    have hfe : (fun v ↦ (1 / 2 : ℝ) * ‖S_op v - z_shift‖ ^ 2 + reg * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        trackingObjective S_op z_shift reg := funext fun v ↦ by
      dsimp [trackingObjective]; ring
    change HasFDerivAt (trackingObjective S_op z_shift reg) J' u
    rw [← hfe]
    refine hsum.congr_fderiv ?_
    ext h
    simp [J', obs_u, _root_.add_apply, _root_.smul_apply]
  have hG_val : ∀ v : U, ∀ b x, G v (b, x) =
      if b then contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v) x.1 - ψ₂ x
      else ψ₁ x - contRep1D α₀ β₀ (linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ v) x.1 := by
    intro v b x
    cases b
    · dsimp [G, toProdBCF, ψProd]; rw [h1ZeroToBCF_coe α₀ β₀ hαβ]; ring
    · dsimp [G, toProdBCF, ψProd]; rw [h1ZeroToBCF_coe α₀ β₀ hαβ]
  obtain ⟨M, hMr, hMf, _, hMsupp, hMVI⟩ :=
    exists_radonMultiplier_slater (U := U) (X := Bool × Icc α₀ β₀) hconv hJ_conv hG_conv
      hJ_fderiv hG_fderiv hu.1
      (fun ⟨b, x⟩ ↦ by
        rw [hG_val u b x]
        cases b
        · exact sub_nonpos.mpr (hu.2 x).1
        · exact sub_nonpos.mpr (hu.2 x).2)
      (fun v ⟨hvK, hgv⟩ ↦ hmin ⟨hvK, fun x ↦
        ⟨sub_nonpos.mp (by have := hgv (false, x); rwa [hG_val v false x] at this),
         sub_nonpos.mp (by have := hgv (true, x); rwa [hG_val v true x] at this)⟩⟩)
      (by
        rcases hslater with ⟨v₀, hv₀, hsl⟩
        refine ⟨v₀, hv₀, fun ⟨b, x⟩ ↦ ?_⟩
        rw [hG_val v₀ b x]
        cases b
        · exact sub_neg.mpr (hsl x).1
        · exact sub_neg.mpr (hsl x).2)
  let y := linear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ u
  let evalM : StrongDual ℝ (BoxH1Zero1D α₀ β₀) := evalBilateralMeasCLM α₀ β₀ hαβ M
  let p := solutionOperator (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
    (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalM)
  refine ⟨M, hMr, hMf, ?_, p, ?_, ?_⟩
  · have hset : {p : Bool × Icc α₀ β₀ | if p.1 then contRep1D α₀ β₀ y p.2.1 < ψ₂ p.2
        else ψ₁ p.2 < contRep1D α₀ β₀ y p.2.1} = {p : Bool × Icc α₀ β₀ | G u p < 0} := by
      ext ⟨b, x⟩
      change (if b then contRep1D α₀ β₀ y x.1 < ψ₂ x else ψ₁ x < contRep1D α₀ β₀ y x.1) ↔
        G u (b, x) < 0
      rw [hG_val u b x]
      cases b <;> simp [y]
    rwa [hset]
  · exact bilateral_adjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ yd y M
  · intro v hv
    refine bilateral_kkt_vi_step α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd reg u v M p
      (fun w ↦ by
        have hs := solutionOperator_spec (dirichlet1DForm α₀ β₀ κ_c c₀ hκ hc₀)
          (dirichlet1DForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀)
            ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalM) w
        have hd := h1ZeroL2Dual_apply (const1 α₀) (const1 β₀)
          ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) w
        have hi : ⟪(boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd),
            h1ZeroVal (const1 α₀) (const1 β₀) w⟫_ℝ =
            ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ w⟫_ℝ := by
          rw [← boxToIntervalL2_inner α₀ β₀, (boxToIntervalL2 α₀ β₀).apply_symm_apply]
          rfl
        exact hs.trans (by change h1ZeroL2Dual _ _ _ w + evalM w = _; rw [hd, hi])) ?_
    have hvi := hMVI v hv
    have hJ'_eq : J' (v - u) =
        ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B
          (v - u))⟫_ℝ + reg * ⟪u, v - u⟫_ℝ := by
      have hobs_eq : obs_u = h1ZeroVal1D α₀ β₀ y - yd :=
        bilateral_obs_eq α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f₀ yd u
      have hraw : ((innerSL ℝ obs_u).comp S_op + reg • innerSL ℝ u) (v - u) =
          ⟪obs_u, S_op (v - u)⟫_ℝ + reg * ⟪u, v - u⟫_ℝ :=
        dual_tracking_apply S_op obs_u reg u (v - u)
      calc J' (v - u)
          = ⟪obs_u, S_op (v - u)⟫_ℝ + reg * ⟪u, v - u⟫_ℝ := hraw
        _ = ⟪h1ZeroVal1D α₀ β₀ y - yd,
              h1ZeroVal1D α₀ β₀ (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u))⟫_ℝ +
              reg * ⟪u, v - u⟫_ℝ := by
              rw [hobs_eq]; rfl
    have hev_eq : evalM (linear1DStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ B (v - u)) =
        ∫ x : Bool × Icc α₀ β₀, (G' (v - u)) x ∂M :=
      evalBilateralMeasCLM_apply_eq α₀ β₀ hαβ M _
    linarith [hvi, hJ'_eq, hev_eq]

end BilateralLinear1DPointwiseControl

section Semilinear1DPointwiseControl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
  (φ : ℝ → ℝ) (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
  (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
  (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
  (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ)

/-- Pointwise upper-constrained admissible control set for the semilinear 1D Dirichlet PDE
`-κ_c y'' + c₀ y + φ(y) = f₀ + B u`, `y ≤ ψ` on `[α₀, β₀]`. -/
def semilinear1DPointwiseAdmissible (K : Set U) (ψ : Icc α₀ β₀ →ᵇ ℝ) : Set U :=
  {u ∈ K | ∀ x : Icc α₀ β₀, contRep1D α₀ β₀
    (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) x.1 ≤ ψ x}

/-- Linearized state sensitivity `u_lin ↦ dy(u) ∈ BoxH1Zero1D α₀ β₀` for the semilinear
Dirichlet PDE at control `u`. -/
def semilinear1DLinearizedStateOp (u : U) : U →L[ℝ] BoxH1Zero1D α₀ β₀ :=
  (solutionOperator
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)).comp
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)

omit [CompleteSpace U] in
lemma hasFDerivAt_semilinear1DState (u : U) :
    HasFDerivAt (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀)
      (semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) u := by
  have hS := hasFDerivAt_box1DSemilinearSolution α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn (f₀ + B u)
  have haff : HasFDerivAt (fun z : U ↦ f₀ + B z) B u := by
    simpa [add_comm] using (B.hasFDerivAt.const_add f₀)
  refine (hS.comp u haff).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [semilinear1DLinearizedStateOp, ContinuousLinearMap.comp_apply]
  refine solutionOperator_unique
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    fun v ↦ ?_
  exact solutionOperator_spec _ _ _ v

/-- Concrete linearized Radon-measure adjoint `p ∈ BoxH1Zero1D α₀ β₀` solving
`-κ_c p'' + (c₀ + φ'(y(u))) p = y(u) - yd + μ`. -/
def semilinear1DRadonAdjoint (u : U)
    (μ : Measure (Icc α₀ β₀)) [IsFiniteMeasure μ] : BoxH1Zero1D α₀ β₀ :=
  let y := semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
  solutionOperator
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀ y - yd)) + evalMeasCLM α₀ β₀ hαβ μ)

omit [CompleteSpace U] in
theorem semilinear1DRadonAdjoint_spec (u : U)
    (μ : Measure (Icc α₀ β₀)) [IsFiniteMeasure μ] (v : BoxH1Zero1D α₀ β₀) :
    semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
        (semilinear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u μ) v =
      ⟪h1ZeroVal1D α₀ β₀
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd,
        h1ZeroVal1D α₀ β₀ v⟫_ℝ +
        ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ v x.1 ∂μ := by
  have hs := solutionOperator_spec
    (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd)) +
      evalMeasCLM α₀ β₀ hαβ μ) v
  have hsr_eq : semilinear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u μ =
      solutionOperator
        (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀)
          ((boxToIntervalL2 α₀ β₀).symm (h1ZeroVal1D α₀ β₀
            (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) - yd)) +
          evalMeasCLM α₀ β₀ hαβ μ) := rfl
  rw [hsr_eq, hs, _root_.add_apply, h1ZeroL2Dual_apply, ← boxToIntervalL2_inner α₀ β₀,
    (boxToIntervalL2 α₀ β₀).apply_symm_apply]
  congr 1

omit [CompleteSpace U] in
/-- **Zowe–Kurcyusz / Casas Radon-measure KKT system for pointwise state-constrained
semilinear elliptic PDEs**: at any minimizer `u*` satisfying linearized Slater regularity
`∃ v₀ ∈ K, ∀ x, y(u*)(x) + Dy(u*)(v₀ - u*)(x) < ψ(x)`, there exist a finite regular
Borel measure `μ : Measure (Icc α₀ β₀)` and linearized Radon-measure adjoint `p` solving
the adjoint PDE, complementary slackness, and the first-order optimality VI. This statement
differs from [casasm1986] Theorem 5.2 by specializing to the 1D monotone `C¹` semilinear
Dirichlet PDE on `BoxH1Zero1D α₀ β₀` under linearized Slater regularity. -/
@[main_result, cite casasm1986 "Theorem 5.2, semilinear pointwise state-constrained KKT"
  (relation := specializes)]
theorem exists_semilinear1D_pointwise_radon_kkt {K : Set U}
    (hconv : Convex ℝ K) (ψ : Icc α₀ β₀ →ᵇ ℝ) {u : U}
    (hu : u ∈ semilinear1DPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ K ψ)
    (hmin : IsMinOn
      (semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg)
      (semilinear1DPointwiseAdmissible α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ K ψ) u)
    (hslater : ∃ v₀ ∈ K, ∀ x : Icc α₀ β₀,
      contRep1D α₀ β₀
          (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) x.1 +
        contRep1D α₀ β₀ (semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
          B f₀ u (v₀ - u)) x.1 < ψ x) :
    ∃ (μ : Measure (Icc α₀ β₀)) (_ : μ.Regular) (_ : IsFiniteMeasure μ),
      let y := semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
      let p := semilinear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u μ
      (∫ x : Icc α₀ β₀, (contRep1D α₀ β₀ y x.1 - ψ x) ∂μ = 0) ∧
      μ {x : Icc α₀ β₀ | contRep1D α₀ β₀ y x.1 < ψ x} = 0 ∧
      (∀ v : BoxH1Zero1D α₀ β₀,
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u p v =
          ⟪h1ZeroVal1D α₀ β₀ y - yd, h1ZeroVal1D α₀ β₀ v⟫_ℝ +
            ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ v x.1 ∂μ) ∧
      (∀ v ∈ K, 0 ≤ ⟪B (v - u), h1ZeroVal (const1 α₀) (const1 β₀) p⟫_ℝ +
        reg * ⟪u, v - u⟫_ℝ) := by
  let : CompactSpace (Icc α₀ β₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Icc α₀ β₀) := ⟨⟨α₀, left_mem_Icc.mpr hαβ.le⟩⟩
  let J := semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
  let p_adj := semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u
  let J' : StrongDual ℝ U :=
    (innerSL ℝ (h1ZeroVal (const1 α₀) (const1 β₀) p_adj)).comp B + reg • innerSL ℝ u
  have hJ_fderiv : HasFDerivAt J J' u :=
    hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg u
  let G : U → (Icc α₀ β₀ →ᵇ ℝ) := fun v ↦
    h1ZeroToBCF α₀ β₀ hαβ.le
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ v) - ψ
  let G' : U →L[ℝ] (Icc α₀ β₀ →ᵇ ℝ) :=
    (h1ZeroToBCF α₀ β₀ hαβ.le).comp
      (semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
  have hG_fderiv : HasFDerivAt G G' u :=
    ((h1ZeroToBCF α₀ β₀ hαβ.le).hasFDerivAt.comp u
      (hasFDerivAt_semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)).sub_const ψ
  let J_lin : U → ℝ := fun v ↦ J u + J' (v - u)
  let G_lin : U → (Icc α₀ β₀ →ᵇ ℝ) := fun v ↦ G u + G' (v - u)
  have hJ_lin_conv : ConvexOn ℝ K J_lin := by
    refine ⟨hconv, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
    dsimp [J_lin]
    rw [show (a • v₁ + b • v₂) - u = a • (v₁ - u) + b • (v₂ - u) by
      calc (a • v₁ + b • v₂) - u = (a • v₁ + b • v₂) - (a + b) • u := by rw [hab, one_smul]
        _ = a • (v₁ - u) + b • (v₂ - u) := by rw [add_smul, smul_sub, smul_sub]; abel]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * J u + b * J u = J u := by rw [← add_mul, hab, one_mul]
    linarith
  have hG_lin_conv : ∀ x : Icc α₀ β₀, ConvexOn ℝ K (fun v ↦ G_lin v x) := fun x ↦ by
    refine ⟨hconv, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
    dsimp [G_lin]
    rw [show (a • v₁ + b • v₂) - u = a • (v₁ - u) + b • (v₂ - u) by
      calc (a • v₁ + b • v₂) - u = (a • v₁ + b • v₂) - (a + b) • u := by rw [hab, one_smul]
        _ = a • (v₁ - u) + b • (v₂ - u) := by rw [add_smul, smul_sub, smul_sub]; abel]
    rw [map_add, map_smul, map_smul]
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]
    have h1 : a * G u x + b * G u x = G u x := by rw [← add_mul, hab, one_mul]
    linarith
  have hJ_lin_fderiv : HasFDerivAt J_lin J' u := by
    have he : J_lin = fun v ↦ (J u - J' u) + J' v := funext fun v ↦ by
      dsimp [J_lin]; rw [map_sub]; abel
    rw [he]
    exact J'.hasFDerivAt.const_add _
  have hG_lin_fderiv : HasFDerivAt G_lin G' u := by
    have he : G_lin = fun v ↦ (G u - G' u) + G' v := funext fun v ↦ by
      dsimp [G_lin]; rw [map_sub]; abel
    rw [he]
    exact G'.hasFDerivAt.const_add _
  have hstrict_min : ∀ v ∈ K, (∀ x, G_lin v x < 0) → 0 ≤ J' (v - u) := by
    intro v hvK hlt
    obtain ⟨δ, hδ, hlt_bd⟩ := exists_neg_bound_of_lt_zero (G_lin v) hlt
    have hlitt := hasFDerivAt_iff_isLittleO_nhds_zero.mp hG_fderiv
    have hε_small : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖G (u + t • (v - u)) - G u - G' (t • (v - u))‖ ≤
          (δ / (2 * (‖v - u‖ + 1))) * ‖t • (v - u)‖ := by
      have hsub := (Asymptotics.isLittleO_iff.mp hlitt)
        (show (0 : ℝ) < δ / (2 * (‖v - u‖ + 1)) by positivity)
      have hline : Tendsto (fun t : ℝ ↦ t • (v - u)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ t • (v - u)) := continuous_id.smul continuous_const
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      filter_upwards [hline.eventually hsub] with t ht
      simpa [add_sub_cancel_left] using ht
    have hnonneg_t : ∀ᶠ t : ℝ in 𝓝[>] 0, J u ≤ J (u + t • (v - u)) := by
      filter_upwards [hε_small, Ioo_mem_nhdsGT zero_lt_one] with t hrem ⟨ht0, ht1⟩
      have hmemK : u + t • (v - u) ∈ K := by
        have heq : u + t • (v - u) = (1 - t) • u + t • v := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hconv hu.1 hvK (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      have hfeas_t : ∀ x, G (u + t • (v - u)) x ≤ 0 := fun x ↦ by
        have hrem_pt := ((G (u + t • (v - u)) - G u - t • G' (v - u)).norm_coe_le_norm x).trans
          (by simpa [map_smul] using hrem)
        have h1 : G (u + t • (v - u)) x ≤
            G u x + t * (G' (v - u) x) +
              (δ / (2 * (‖v - u‖ + 1))) * ‖t • (v - u)‖ := by
          simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply,
            smul_eq_mul, Real.norm_eq_abs] at hrem_pt
          linarith [le_abs_self (G (u + t • (v - u)) x - G u x - t * G' (v - u) x)]
        have hrem_bound : (δ / (2 * (‖v - u‖ + 1))) * ‖t • (v - u)‖ ≤ t * δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
          have hfrac : ‖v - u‖ ≤ ‖v - u‖ + 1 := by linarith
          calc (δ / (2 * (‖v - u‖ + 1))) * (t * ‖v - u‖)
              = (t * δ / 2) * (‖v - u‖ / (‖v - u‖ + 1)) := by field_simp
            _ ≤ (t * δ / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr hfrac) (by positivity)
            _ = t * δ / 2 := mul_one _
        have hG_est : G u x + t * (G' (v - u) x) ≤ -(t * δ) := by
          have hconv_x : G u x + t * G' (v - u) x = (1 - t) * G u x + t * G_lin v x := by
            dsimp [G_lin]; ring
          rw [hconv_x]
          have hGu_x : G u x ≤ 0 := sub_nonpos.mpr (hu.2 x)
          nlinarith [hGu_x, hlt_bd x, sub_nonneg.mpr ht1.le, ht0.le]
        nlinarith [h1, hrem_bound, hG_est, mul_pos ht0 hδ]
      exact hmin ⟨hmemK, fun x ↦ sub_nonpos.mp (hfeas_t x)⟩
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
      simpa only [zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u)).const_add u
    have hJ_d : HasDerivAt (fun t : ℝ ↦ J (u + t • (v - u))) (J' (v - u)) 0 := by
      have hJ0 : HasFDerivAt J J' (u + (0 : ℝ) • (v - u)) := by simpa using hJ_fderiv
      exact hJ0.comp_hasDerivAt 0 hline
    have hlim : Tendsto (fun t : ℝ ↦ (J (u + t • (v - u)) - J u) / t)
        (𝓝[>] 0) (𝓝 (J' (v - u))) := by
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hJ_d.hasDerivWithinAt).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ univ \ {0} from
          fun _ ht ↦ ⟨trivial, ne_of_gt ht⟩))
      refine hslope.congr fun t ↦ ?_
      simp [slope_def_field]
    refine ge_of_tendsto hlim ?_
    filter_upwards [hnonneg_t, eventually_mem_nhdsWithin] with t ht_le ht0
    exact div_nonneg (sub_nonneg.mpr ht_le) (le_of_lt ht0)
  have hlin_min : IsMinOn J_lin {v ∈ K | ∀ x, G_lin v x ≤ 0} u := by
    intro v ⟨hvK, hv_le⟩
    dsimp [J_lin]
    rw [sub_self, map_zero, add_zero]
    rcases hslater with ⟨v₀, hv₀K, hv₀_lt⟩
    have hmix : ∀ ε ∈ Ioo (0 : ℝ) 1, 0 ≤ J' (((1 - ε) • v + ε • v₀) - u) := fun ε hε ↦ by
      refine hstrict_min ((1 - ε) • v + ε • v₀)
        (hconv hvK hv₀K (sub_nonneg.mpr hε.2.le) hε.1.le (by ring)) fun x ↦ ?_
      have hdiff : ((1 - ε) • v + ε • v₀) - u = (1 - ε) • (v - u) + ε • (v₀ - u) := by
        calc ((1 - ε) • v + ε • v₀) - u
            = ((1 - ε) • v + ε • v₀) - ((1 - ε) + ε) • u := by
                rw [show (1 - ε) + ε = (1 : ℝ) by ring, one_smul]
          _ = (1 - ε) • (v - u) + ε • (v₀ - u) := by rw [add_smul, smul_sub, smul_sub]; abel
      dsimp [G_lin]
      rw [hdiff, map_add, map_smul, map_smul]
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
        smul_eq_mul]
      have hlin_x : G u x + ((1 - ε) * G' (v - u) x + ε * G' (v₀ - u) x) =
          (1 - ε) * G_lin v x + ε * (G u x + G' (v₀ - u) x) := by
        dsimp [G_lin]; ring
      rw [hlin_x]
      have hv₀_x : G u x + G' (v₀ - u) x < 0 := by
        have hv₀_lt_x := hv₀_lt x
        dsimp [G, G']
        change contRep1D α₀ β₀
            (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) x.1 - ψ x +
          contRep1D α₀ β₀ (semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
            B f₀ u (v₀ - u)) x.1 < 0
        linarith
      nlinarith [hv_le x, hv₀_x, hε.1, hε.2]
    have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) * J' (v - u) + ε * J' (v₀ - u))
        (𝓝[>] 0) (𝓝 (J' (v - u))) := by
      have hc : Continuous (fun ε : ℝ ↦ (1 - ε) * J' (v - u) + ε * J' (v₀ - u)) := by
        fun_prop
      have hh := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
      simpa using hh.tendsto
    have hnonneg : 0 ≤ J' (v - u) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h1 := hmix ε hε
      have hdiff : ((1 - ε) • v + ε • v₀) - u = (1 - ε) • (v - u) + ε • (v₀ - u) := by
        calc ((1 - ε) • v + ε • v₀) - u
            = ((1 - ε) • v + ε • v₀) - ((1 - ε) + ε) • u := by
                rw [show (1 - ε) + ε = (1 : ℝ) by ring, one_smul]
          _ = (1 - ε) • (v - u) + ε • (v₀ - u) := by rw [add_smul, smul_sub, smul_sub]; abel
      rwa [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    linarith
  obtain ⟨μ, hμr, hμf, hcomp, hsupp, hVI⟩ :=
    exists_radonMultiplier_slater (U := U) (X := Icc α₀ β₀) hconv hJ_lin_conv hG_lin_conv
      hJ_lin_fderiv hG_lin_fderiv hu.1 (fun x ↦ by
        dsimp [G_lin]; rw [sub_self, map_zero]
        change G u x + 0 ≤ 0; rw [add_zero]
        exact sub_nonpos.mpr (hu.2 x))
      hlin_min (by
        rcases hslater with ⟨v₀, hv₀, hsl⟩
        refine ⟨v₀, hv₀, fun x ↦ ?_⟩
        dsimp [G_lin, G, G']
        have hx := hsl x
        change contRep1D α₀ β₀
            (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u) x.1 - ψ x +
          contRep1D α₀ β₀ (semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
            B f₀ u (v₀ - u)) x.1 < 0
        linarith)
  refine ⟨μ, hμr, hμf, ?_, ?_, ?_, ?_⟩
  · simpa [G_lin, G, h1ZeroToBCF] using hcomp
  · simpa [G_lin, G, h1ZeroToBCF] using hsupp
  · exact semilinear1DRadonAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u μ
  · intro v hv
    have hvi := hVI v hv
    let d := v - u
    let dy := semilinear1DLinearizedStateOp α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u d
    let y := semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
    let p := semilinear1DRadonAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u μ
    have hadj := semilinear1DRadonAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      B f₀ yd u μ dy
    have hpadj := semilinear1DAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd u dy
    have hsymm_form : ∀ w₁ w₂ : BoxH1Zero1D α₀ β₀,
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u w₁ w₂ =
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u w₂ w₁ := by
      intro w₁ w₂
      dsimp only [semilinear1DLinearForm]
      simp only [_root_.add_apply]
      congr 1
      · exact dirichlet1DForm_symm α₀ β₀ κ_c c₀ hκ hc₀ w₁ w₂
      · rw [nemytskii1DFDeriv_apply, nemytskii1DFDeriv_apply]
        exact setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ ↦ by ring)
    have hdy_spec : semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u dy p =
        ⟪B d, h1ZeroVal (const1 α₀) (const1 β₀) p⟫_ℝ := by
      have hs := solutionOperator_spec
        (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) (B d)) p
      change semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u dy p = _ at hs
      rw [hs, h1ZeroL2Dual_apply]
    have hdy_padj : semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u
        dy p_adj = ⟪B d, h1ZeroVal (const1 α₀) (const1 β₀) p_adj⟫_ℝ := by
      have hs := solutionOperator_spec
        (semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (semilinear1DLinearForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u)
        (h1ZeroL2Dual (const1 α₀) (const1 β₀) (B d)) p_adj
      change semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ u dy p_adj = _ at hs
      rw [hs, h1ZeroL2Dual_apply]
    have hJ'_eq : J' d = ⟪B d, h1ZeroVal (const1 α₀) (const1 β₀) p_adj⟫_ℝ + reg * ⟪u, d⟫_ℝ := by
      simp only [J', _root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (h1ZeroVal (const1 α₀) (const1 β₀) p_adj) (B d)]
    have hint_eq : ∫ x : Icc α₀ β₀, (G' d) x ∂μ =
        ∫ x : Icc α₀ β₀, contRep1D α₀ β₀ dy x.1 ∂μ := rfl
    have hpair : J' d + ∫ x : Icc α₀ β₀, (G' d) x ∂μ =
        ⟪B d, h1ZeroVal (const1 α₀) (const1 β₀) p⟫_ℝ + reg * ⟪u, d⟫_ℝ := by
      rw [hJ'_eq, hint_eq]
      have h1 := hpadj
      rw [hsymm_form p_adj dy, hdy_padj] at h1
      have h2 := hadj
      rw [hsymm_form p dy, hdy_spec] at h2; linarith
    exact hpair ▸ hvi

end Semilinear1DPointwiseControl

end OptimizationDynamics.OptimalControl.PointwiseStateConstrained
