/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.ConicDuality
import OptimizationDynamics.Meta.Provenance

/-!
# Second-order cone programming (SOCP) duality

This module formalizes the second-order (Lorentz / ice-cream) cone `secondOrderCone H` on
`WithLp 2 (ℝ × H)` for a real inner product space `H`, along with its self-duality, interior
characterization, Jordan-product complementary slackness, and strong SOCP duality under Slater's
condition (for both standard-form conic SOCPs and multi-constraint canonical inequality SOCPs).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

section SecondOrderCone

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The second-order (Lorentz / ice-cream) cone `{(t, x) ∈ ℝ × H | ‖x‖ ≤ t}` in
`WithLp 2 (ℝ × H)`. -/
def secondOrderCone : ProperCone ℝ (WithLp 2 (ℝ × H)) where
  carrier := {z | ‖(WithLp.ofLp z).2‖ ≤ (WithLp.ofLp z).1}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    change ‖(WithLp.ofLp (x + y)).2‖ ≤ (WithLp.ofLp (x + y)).1
    rw [WithLp.ofLp_add, Prod.snd_add, Prod.fst_add]
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  smul_mem' := fun r {x} hx ↦ by
    change ‖(r : ℝ) • (WithLp.ofLp x).2‖ ≤ (r : ℝ) * (WithLp.ofLp x).1
    rw [norm_smul, Real.norm_of_nonneg r.2]
    exact mul_le_mul_of_nonneg_left hx r.2
  isClosed' :=
    isClosed_le (WithLp.sndL 2 ℝ ℝ H).continuous.norm (WithLp.fstL 2 ℝ ℝ H).continuous

variable {H}

@[simp]
theorem mem_secondOrderCone_iff {z : WithLp 2 (ℝ × H)} :
    z ∈ secondOrderCone H ↔ ‖(WithLp.ofLp z).2‖ ≤ (WithLp.ofLp z).1 :=
  Iff.rfl

/-- **Self-duality of the second-order cone** ([boyd2004], Example 2.25).
`ProperCone.innerDual (secondOrderCone H)` equals `secondOrderCone H` in any real Hilbert space
`H`. -/
@[main_result, cite boyd2004 "Example 2.25, self-duality of the second-order cone"
  (relation := exact)]
theorem isSelfDualCone_secondOrderCone [CompleteSpace H] :
    IsSelfDualCone (secondOrderCone H) := by
  ext w
  constructor
  · intro hw
    rw [mem_secondOrderCone_iff]
    by_cases hw2 : (WithLp.ofLp w).2 = 0
    · let e : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1, 0)
      have he : e ∈ (secondOrderCone H : Set (WithLp 2 (ℝ × H))) := by simp [e]
      have h0 : 0 ≤ ⟪e, w⟫_ℝ := (ProperCone.mem_innerDual.mp hw) he
      rw [WithLp.prod_inner_apply] at h0
      simp only [e, RCLike.inner_apply, conj_trivial, mul_one,
        inner_zero_left, add_zero] at h0
      change 0 ≤ (WithLp.ofLp w).1 at h0
      rw [hw2, norm_zero]
      exact h0
    · have hnorm_pos : 0 < ‖(WithLp.ofLp w).2‖ := norm_pos_iff.mpr hw2
      let z : WithLp 2 (ℝ × H) := WithLp.toLp 2 (‖(WithLp.ofLp w).2‖, -(WithLp.ofLp w).2)
      have hz : z ∈ (secondOrderCone H : Set (WithLp 2 (ℝ × H))) := by
        simp [z, norm_neg]
      have h0 : 0 ≤ ⟪z, w⟫_ℝ := (ProperCone.mem_innerDual.mp hw) hz
      rw [WithLp.prod_inner_apply] at h0
      simp only [z, RCLike.inner_apply, conj_trivial, inner_neg_left,
        real_inner_self_eq_norm_sq] at h0
      have hmul : 0 ≤ ‖(WithLp.ofLp w).2‖ * ((WithLp.ofLp w).1 - ‖(WithLp.ofLp w).2‖) := by
        have hsq : ‖(WithLp.ofLp w).2‖ ^ 2 = ‖(WithLp.ofLp w).2‖ * ‖(WithLp.ofLp w).2‖ := sq _
        linarith
      have hdiff := nonneg_of_mul_nonneg_right hmul hnorm_pos
      linarith
  · intro hw
    rw [ProperCone.mem_innerDual]
    intro z hz
    simp only [SetLike.mem_coe, mem_secondOrderCone_iff] at hw hz
    rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    have hcs : -⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℝ ≤
        ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp w).2‖ := by
      simpa [inner_neg_left, norm_neg] using
        real_inner_le_norm (-(WithLp.ofLp z).2) (WithLp.ofLp w).2
    have hmul : ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp w).2‖ ≤
        (WithLp.ofLp z).1 * (WithLp.ofLp w).1 :=
      mul_le_mul hz hw (norm_nonneg _) (le_trans (norm_nonneg _) hz)
    nlinarith [mul_comm (WithLp.ofLp w).1 (WithLp.ofLp z).1]

/-- **Interior of the second-order cone.** A pair `(t, x)` lies in `interior (secondOrderCone H)`
if and only if `‖x‖ < t`. -/
@[main_result, folklore]
theorem mem_interior_secondOrderCone_iff {z : WithLp 2 (ℝ × H)} :
    z ∈ interior (secondOrderCone H : Set (WithLp 2 (ℝ × H))) ↔
      ‖(WithLp.ofLp z).2‖ < (WithLp.ofLp z).1 := by
  let U : Set (WithLp 2 (ℝ × H)) := {w | ‖(WithLp.ofLp w).2‖ < (WithLp.ofLp w).1}
  have hU_open : IsOpen U :=
    isOpen_lt (WithLp.sndL 2 ℝ ℝ H).continuous.norm (WithLp.fstL 2 ℝ ℝ H).continuous
  have hU_sub : U ⊆ (secondOrderCone H : Set (WithLp 2 (ℝ × H))) :=
    fun _ hw ↦ mem_secondOrderCone_iff.mpr (le_of_lt hw)
  constructor
  · intro hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hball⟩ := hz
    by_contra! hle
    let z' : WithLp 2 (ℝ × H) := WithLp.toLp 2 ((WithLp.ofLp z).1 - ε / 2, (WithLp.ofLp z).2)
    have hdist : dist z' z < ε := by
      rw [dist_eq_norm]
      have hsub : z' - z = WithLp.toLp 2 (-(ε / 2), (0 : H)) := by
        apply WithLp.ofLp_injective
        ext <;> simp [z']
      rw [hsub]
      have hnsq : ‖WithLp.toLp 2 (-(ε / 2), (0 : H))‖ ^ 2 = (-(ε / 2)) ^ 2 + ‖(0 : H)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, abs_of_pos hε]
      have hn : ‖WithLp.toLp 2 (-(ε / 2), (0 : H))‖ = ε / 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hnsq]
        simp
      rw [hn]
      linarith
    have hz' : z' ∈ (secondOrderCone H : Set (WithLp 2 (ℝ × H))) := hball hdist
    simp only [SetLike.mem_coe, mem_secondOrderCone_iff, z'] at hz'
    linarith
  · intro hz
    exact interior_maximal hU_sub hU_open hz

/-- **Jordan-product complementary slackness for the second-order cone.**
If `z, s ∈ secondOrderCone H` satisfy `⟪z, s⟫_ℝ = 0`, then `z₁ • s₂ + s₁ • z₂ = 0`.

This statement differs from [lobo1998] Section 2 by expressing the Jordan-algebra product condition
`z ∘ s = 0` via the single vector identity `z₁ • s₂ + s₁ • z₂ = 0` in an arbitrary Hilbert space
`H`. -/
@[main_result, cite lobo1998 "Section 2, SOCP optimality and complementary slackness"
  (relation := adapted)]
theorem soc_complementary_slackness_jordan {z s : WithLp 2 (ℝ × H)}
    (hz : z ∈ secondOrderCone H) (hs : s ∈ secondOrderCone H) (h0 : ⟪z, s⟫_ℝ = 0) :
    (WithLp.ofLp z).1 • (WithLp.ofLp s).2 + (WithLp.ofLp s).1 • (WithLp.ofLp z).2 = 0 := by
  rw [mem_secondOrderCone_iff] at hz hs
  rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at h0
  rcases eq_or_lt_of_le (le_trans (norm_nonneg _) hz) with hz1 | hz1_pos
  · have hz1' : (WithLp.ofLp z).1 = 0 := hz1.symm
    have hz2 : (WithLp.ofLp z).2 = 0 := norm_eq_zero.mp (le_antisymm (hz1' ▸ hz) (norm_nonneg _))
    rw [hz1', hz2]
    simp
  · rcases eq_or_lt_of_le (le_trans (norm_nonneg _) hs) with hs1 | hs1_pos
    · have hs1' : (WithLp.ofLp s).1 = 0 := hs1.symm
      have hs2 : (WithLp.ofLp s).2 = 0 := norm_eq_zero.mp (le_antisymm (hs1' ▸ hs) (norm_nonneg _))
      rw [hs1', hs2]
      simp
    · have hcs : -⟪(WithLp.ofLp z).2, (WithLp.ofLp s).2⟫_ℝ ≤
          ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp s).2‖ := by
        simpa [inner_neg_left, norm_neg] using
          real_inner_le_norm (-(WithLp.ofLp z).2) (WithLp.ofLp s).2
      have hmul1 : ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp s).2‖ ≤
          (WithLp.ofLp z).1 * ‖(WithLp.ofLp s).2‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      have hmul2 : (WithLp.ofLp z).1 * ‖(WithLp.ofLp s).2‖ ≤
          (WithLp.ofLp z).1 * (WithLp.ofLp s).1 :=
        mul_le_mul_of_nonneg_left hs hz1_pos.le
      have h1 : (WithLp.ofLp z).1 * (WithLp.ofLp s).1 =
          ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp s).2‖ := by linarith
      have h2 : (WithLp.ofLp z).1 * ‖(WithLp.ofLp s).2‖ =
          (WithLp.ofLp z).1 * (WithLp.ofLp s).1 := by linarith
      have hs_norm : ‖(WithLp.ofLp s).2‖ = (WithLp.ofLp s).1 :=
        mul_left_cancel₀ hz1_pos.ne' h2
      have hz_norm : ‖(WithLp.ofLp z).2‖ = (WithLp.ofLp z).1 := by
        rw [hs_norm] at h1
        exact mul_right_cancel₀ hs1_pos.ne' h1.symm
      have h0' : ⟪(WithLp.ofLp s).2, (WithLp.ofLp z).2⟫_ℝ =
          -((WithLp.ofLp z).1 * (WithLp.ofLp s).1) := by
        rw [real_inner_comm]
        linarith
      have hsq : ‖(WithLp.ofLp z).1 • (WithLp.ofLp s).2 +
          (WithLp.ofLp s).1 • (WithLp.ofLp z).2‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hz1_pos.le,
          Real.norm_of_nonneg hs1_pos.le, real_inner_smul_left, real_inner_smul_right,
          h0', hz_norm, hs_norm]
        nlinarith [mul_comm (WithLp.ofLp s).1 (WithLp.ofLp z).1]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end SecondOrderCone

section ProductCone

variable {I : Type*}

/-- Finite `L²`-product of proper cones over an index type `I`. -/
def piProperCone (E : I → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (K : ∀ i, ProperCone ℝ (E i)) :
    ProperCone ℝ (PiLp 2 E) where
  carrier := {x | ∀ i, x i ∈ (K i : Set (E i))}
  zero_mem' i := (K i).zero_mem
  add_mem' hx hy i := (K i).add_mem (hx i) (hy i)
  smul_mem' r _ hx i := (K i).smul_mem (hx i) r.2
  isClosed' := by
    have heq : {x : PiLp 2 E | ∀ i, x i ∈ (K i : Set (E i))} =
        ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' (K i : Set (E i)) := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ (K i).isClosed.preimage ?_
    exact PiLp.continuous_apply 2 E i

theorem mem_piProperCone_iff {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (K : ∀ i, ProperCone ℝ (E i)) {x : PiLp 2 E} :
    x ∈ piProperCone E K ↔ ∀ i, x i ∈ K i :=
  Iff.rfl

theorem innerDual_piProperCone [Fintype I] (E : I → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (K : ∀ i, ProperCone ℝ (E i)) :
    ProperCone.innerDual (piProperCone E K : Set (PiLp 2 E)) =
      (piProperCone E fun i ↦ ProperCone.innerDual (K i : Set (E i)) : Set (PiLp 2 E)) := by
  classical
  ext y
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual]
  constructor
  · intro hy i
    rw [SetLike.mem_coe, ProperCone.mem_innerDual]
    intro z hz
    let x : PiLp 2 E := WithLp.toLp 2 (Pi.single i z)
    have hx : x ∈ (piProperCone E K : Set (PiLp 2 E)) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [x, hz]
      · simp [x, Pi.single_eq_of_ne hj]
    have h0 := hy hx
    rw [PiLp.inner_apply] at h0
    have hsingle : ∑ j : I, ⟪x j, y j⟫_ℝ = ⟪z, y i⟫_ℝ := by
      have : ∀ j : I, ⟪x j, y j⟫_ℝ = if j = i then ⟪z, y i⟫_ℝ else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [x]
        · simp [x, hj]
      simp [this]
    simpa [hsingle] using h0
  · intro hy x hx
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ ProperCone.mem_innerDual.mp (hy i) (hx i)

theorem isSelfDualCone_piProperCone [Fintype I] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} (hK : ∀ i, IsSelfDualCone (K i)) :
    IsSelfDualCone (piProperCone E K) := by
  ext y
  rw [← SetLike.mem_coe, innerDual_piProperCone]
  simp only [SetLike.mem_coe, mem_piProperCone_iff]
  exact forall_congr' fun i ↦ by rw [(hK i).innerDual_eq]

theorem mem_interior_piProperCone_iff [Finite I] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (K : ∀ i, ProperCone ℝ (E i)) {x : PiLp 2 E} :
    x ∈ interior (piProperCone E K : Set (PiLp 2 E)) ↔
      ∀ i, x i ∈ interior (K i : Set (E i)) := by
  have heq : (piProperCone E K : Set (PiLp 2 E)) =
      ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' (K i : Set (E i)) := by
    ext z
    simp only [SetLike.mem_coe, mem_piProperCone_iff, Set.mem_iInter, Set.mem_preimage]
  constructor
  · intro hx i
    classical
    let φ : E i → PiLp 2 E := fun z ↦
      WithLp.toLp 2 fun j ↦ if h : j = i then h ▸ z else x j
    have hφ_cont : Continuous φ := by
      refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte]
        exact continuous_id
      · simp only [hj, ↓reduceDIte]
        exact continuous_const
    have hx_mem : x ∈ (piProperCone E K : Set (PiLp 2 E)) := interior_subset hx
    have hpre : φ ⁻¹' (piProperCone E K : Set (PiLp 2 E)) = (K i : Set (E i)) := by
      ext z
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_piProperCone_iff]
      constructor
      · intro hz
        simpa [φ] using hz i
      · intro hz j
        by_cases hj : j = i
        · subst hj; simpa [φ] using hz
        · simpa [φ, hj] using hx_mem j
    have hx_i : x i ∈ φ ⁻¹' interior (piProperCone E K : Set (PiLp 2 E)) := by
      change φ (x i) ∈ interior (piProperCone E K : Set (PiLp 2 E))
      have hφx : φ (x i) = x := by
        apply WithLp.ofLp_injective
        ext j
        by_cases hj : j = i
        · subst hj; simp [φ]
        · simp [φ, hj]
      rwa [hφx]
    have hsub : φ ⁻¹' interior (piProperCone E K : Set (PiLp 2 E)) ⊆ (K i : Set (E i)) := by
      intro z hz
      rw [← hpre]
      exact Set.mem_preimage.mpr (interior_subset (Set.mem_preimage.mp hz))
    exact interior_maximal hsub (isOpen_interior.preimage hφ_cont) hx_i
  · intro hx
    rw [heq]
    have hU : (⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' interior (K i : Set (E i))) ⊆
        ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' (K i : Set (E i)) :=
      Set.iInter_mono fun _ _ hx' ↦ Set.mem_preimage.mpr (interior_subset (Set.mem_preimage.mp hx'))
    have hU_open : IsOpen (⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' interior (K i : Set (E i))) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (PiLp.continuous_apply 2 E i)
    exact interior_maximal hU hU_open (Set.mem_iInter.mpr hx)

end ProductCone

section SOCPDuality

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **SOCP strong duality under primal Slater (finite-dimensional dual space).**
This statement differs from [lobo1998] Section 2.2 by allowing an infinite-dimensional Hilbert
second-order cone `secondOrderCone H` alongside a finite-dimensional constraint codomain `Y`. -/
@[main_result, cite lobo1998 "Section 2.2, SOCP strong duality under Slater's condition"
  (relation := adapted)]
theorem socp_strong_duality_of_primalSlater [FiniteDimensional ℝ Y]
    (A : WithLp 2 (ℝ × H) →L[ℝ] Y) (b : Y) (c : WithLp 2 (ℝ × H))
    {x₀ : WithLp 2 (ℝ × H)} (hx₀ : ‖(WithLp.ofLp x₀).2‖ < (WithLp.ofLp x₀).1) (hAx₀ : A x₀ = b)
    (hbd : ∃ M : ℝ, ∀ x, IsConicPrimalFeasible (secondOrderCone H) A b x → M ≤ ⟪c, x⟫_ℝ) :
    ∃ y : Y, IsConicDualOptimal (secondOrderCone H) A b c y ∧
      ‖(WithLp.ofLp (c - A.adjoint y)).2‖ ≤ (WithLp.ofLp (c - A.adjoint y)).1 ∧
      (⟪b, y⟫_ℝ : EReal) = conicPrimalValue (secondOrderCone H) A b c ∧
      conicDualValue (secondOrderCone H) A b c = conicPrimalValue (secondOrderCone H) A b c := by
  obtain ⟨y, hy_opt, hby, hgap⟩ :=
    conic_strong_duality_of_primalSlater_finiteDimensional (K := secondOrderCone H)
      (mem_interior_secondOrderCone_iff.mpr hx₀) hAx₀ hbd
  have hsd : IsSelfDualCone (secondOrderCone H) := isSelfDualCone_secondOrderCone
  have hmem : c - A.adjoint y ∈ secondOrderCone H := by
    rw [← hsd.innerDual_eq]
    exact hy_opt.1
  exact ⟨y, hy_opt, mem_secondOrderCone_iff.mp hmem, hby, hgap⟩

/-- **SOCP strong duality and primal attainment under dual Slater** in arbitrary real Hilbert
spaces.

This statement differs from [rockafellar1970b] Theorem 28.2 by specializing dual Slater attainment
to `secondOrderCone H` in arbitrary real Hilbert spaces without finite dimensionality. -/
@[main_result, cite rockafellar1970b "Theorem 28.2 / SOCP dual Slater attainment"
  (relation := adapted)]
theorem socp_primal_attainment_of_dualSlater
    (A : WithLp 2 (ℝ × H) →L[ℝ] Y) (b : Y) (c : WithLp 2 (ℝ × H))
    {x₁ : WithLp 2 (ℝ × H)} (hx₁ : IsConicPrimalFeasible (secondOrderCone H) A b x₁)
    {y₀ : Y} (hy₀ : ‖(WithLp.ofLp (c - A.adjoint y₀)).2‖ < (WithLp.ofLp (c - A.adjoint y₀)).1) :
    ∃ x : WithLp 2 (ℝ × H), IsConicPrimalOptimal (secondOrderCone H) A b c x ∧
      ‖(WithLp.ofLp x).2‖ ≤ (WithLp.ofLp x).1 ∧
      (⟪c, x⟫_ℝ : EReal) = conicDualValue (secondOrderCone H) A b c ∧
      conicDualValue (secondOrderCone H) A b c = conicPrimalValue (secondOrderCone H) A b c := by
  have hsd : IsSelfDualCone (secondOrderCone H) := isSelfDualCone_secondOrderCone
  have hy₀_int : c - A.adjoint y₀ ∈
      interior (ProperCone.innerDual (secondOrderCone H : Set (WithLp 2 (ℝ × H))) :
        Set (WithLp 2 (ℝ × H))) := by
    rw [hsd.innerDual_eq]
    exact mem_interior_secondOrderCone_iff.mpr hy₀
  obtain ⟨x, hx_opt, hcx, hgap⟩ := conic_primal_attainment_of_dualSlater hx₁ hy₀_int
  exact ⟨x, hx_opt, mem_secondOrderCone_iff.mp hx_opt.1.1, hcx, hgap⟩

/-- **Canonical multi-constraint SOCP strong duality.** Given a convex objective `f` on a convex
set `s ⊆ E` and second-order cone constraints `‖A i x + b i‖ ≤ ⟪c i, x⟫ + d i` (`i : I`),
Slater strict feasibility `‖A i x₀ + b i‖ < ⟪c i, x₀⟫ + d i` implies attained dual multipliers
`μ i = (t i, w i) ∈ secondOrderCone (H i)` and zero duality gap via
`conicIneq_strong_duality_of_slater`.

This theorem differs from [lobo1998] Section 2.2 by allowing an arbitrary convex objective `f` on
a normed space `E` rather than a linear objective on `ℝⁿ`. -/
@[main_result, cite lobo1998 "Section 2.2, canonical SOCP Lagrangian duality"
  (relation := adapted)]
theorem socp_ineq_strong_duality_of_slater {E : Type*} {I : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : I → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (A : ∀ i, E →L[ℝ] H i) (b : ∀ i, H i) (c : I → E) (d : I → ℝ)
    {x₀ : E} (hx₀_mem : x₀ ∈ s)
    (hx₀_strict : ∀ i, ‖A i x₀ + b i‖ < ⟪c i, x₀⟫_ℝ + d i) :
    let Y := PiLp 2 fun i : I ↦ WithLp 2 (ℝ × H i)
    let K := piProperCone (fun i : I ↦ WithLp 2 (ℝ × H i)) (fun i ↦ secondOrderCone (H i))
    let G₀ : E →ₗ[ℝ] Y :=
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (-⟪c i, x⟫_ℝ, -(A i x))
        map_add' := fun u v ↦ by
          apply WithLp.ofLp_injective
          funext i
          apply WithLp.ofLp_injective
          rw [PiLp.add_apply, WithLp.ofLp_add]
          ext <;> simp [inner_add_right, map_add, add_comm]
        map_smul' := fun r u ↦ by
          apply WithLp.ofLp_injective
          funext i
          apply WithLp.ofLp_injective
          rw [PiLp.smul_apply, WithLp.ofLp_smul]
          ext <;> simp [inner_smul_right, map_smul] }
    let G : E →L[ℝ] Y :=
      LinearMap.mkContinuous G₀ (Real.sqrt (∑ _i : I, (‖c _i‖ ^ 2 + ‖A _i‖ ^ 2))) fun x ↦ by
        have hsq : ‖G₀ x‖ ^ 2 ≤ (∑ _i : I, (‖c _i‖ ^ 2 + ‖A _i‖ ^ 2)) * ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : I, ‖(G₀ x) i‖ ^ 2
              = ∑ i : I, ((-⟪c i, x⟫_ℝ) ^ 2 + ‖-(A i x)‖ ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
                  rw [WithLp.prod_norm_sq_eq_of_L2]
                  simp
            _ ≤ ∑ i : I, ((‖c i‖ ^ 2 + ‖A i‖ ^ 2) * ‖x‖ ^ 2) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have h1 : (-⟪c i, x⟫_ℝ) ^ 2 ≤ (‖c i‖ * ‖x‖) ^ 2 := by
                    rw [neg_sq, ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (c i) x) 2
                  have h2 : ‖-(A i x)‖ ^ 2 ≤ (‖A i‖ * ‖x‖) ^ 2 := by
                    rw [norm_neg]
                    exact pow_le_pow_left₀ (norm_nonneg _) ((A i).le_opNorm x) 2
                  linarith [show (‖c i‖ * ‖x‖) ^ 2 = ‖c i‖ ^ 2 * ‖x‖ ^ 2 by ring,
                    show (‖A i‖ * ‖x‖) ^ 2 = ‖A i‖ ^ 2 * ‖x‖ ^ 2 by ring]
            _ = (∑ i : I, (‖c i‖ ^ 2 + ‖A i‖ ^ 2)) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
        have hrhs : (Real.sqrt (∑ i : I, (‖c i‖ ^ 2 + ‖A i‖ ^ 2)) * ‖x‖) ^ 2 =
            (∑ i : I, (‖c i‖ ^ 2 + ‖A i‖ ^ 2)) * ‖x‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hrhs]
        exact hsq
    let g₀ : Y := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (d i, b i)
    ∃ μ : Y, (∀ i, ‖(WithLp.ofLp (μ i)).2‖ ≤ (WithLp.ofLp (μ i)).1) ∧
      conicIneqDualValue f s G g₀ μ = conicIneqPrimalValue f s K G g₀ := by
  intro Y K G₀ G g₀
  have hx₀_int : g₀ - G x₀ ∈ interior (K : Set Y) := by
    rw [mem_interior_piProperCone_iff]
    intro i
    rw [mem_interior_secondOrderCone_iff]
    have hcomp : WithLp.ofLp ((g₀ - G x₀) i) = (d i + ⟪c i, x₀⟫_ℝ, b i + A i x₀) := by
      rw [PiLp.sub_apply, WithLp.ofLp_sub]
      ext <;> simp [G, G₀, g₀, sub_neg_eq_add]
    rw [hcomp]
    simpa [add_comm] using hx₀_strict i
  obtain ⟨μ, hμ_mem, hgap⟩ :=
    conicIneq_strong_duality_of_slater hf K G g₀ hx₀_mem hx₀_int
  have hsd : IsSelfDualCone K :=
    isSelfDualCone_piProperCone fun i ↦ isSelfDualCone_secondOrderCone
  rw [hsd.innerDual_eq, mem_piProperCone_iff] at hμ_mem
  exact ⟨μ, fun i ↦ mem_secondOrderCone_iff.mp (hμ_mem i), hgap⟩

end SOCPDuality

end OptimizationDynamics.ConvexDuality
