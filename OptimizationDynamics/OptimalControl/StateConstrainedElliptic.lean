/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.ContinuousMap.Compact
public import OptimizationDynamics.OptimalControl.SemilinearTorusSSC
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Order.Basic
import OptimizationDynamics.Meta.Provenance

/-! # State-constrained elliptic optimal control with Radon measure multipliers (Casas 1986)

Formalizes the flagship first-order optimality theorem of Casas (1986, *SIAM J. Control Optim.* 24)
for state-constrained Hilbert/elliptic optimal control problems:
$$\min_{u \in U} J(u) = \tfrac{1}{2} \|Q u - y_d\|_Y^2 + \tfrac{\alpha}{2} \|u\|_U^2
  \quad\text{s.t.}\quad (S u)(x) \le \psi(x) \;\;\forall x \in K$$
on an arbitrary compact topological space `K`, complete real Hilbert space `U`, real
inner-product space `Y`, continuous linear state map `S : U →L[ℝ] C(K, ℝ)`, continuous linear
observation map `Q : U →L[ℝ] Y`, obstacle `ψ : C(K, ℝ)`, and regularization `α > 0`:

1. **Unconditional existence, uniqueness, and VI (`state_constrained_exists_unique`)**:
   via Hilbert projection onto the closed convex image of the feasible set in `Y × U`!
2. **Casas (1986) KKT existence with positive dual functional `μ ∈ C(K, ℝ)*`
   (`casas_kkt_measure_multiplier`)**:
   under the Slater constraint qualification (`∃ u_s, ∀ x ∈ K, S u_s x < ψ x`), applies
   `geometric_hahn_banach_open` in `C(K, ℝ) × ℝ` (**zero assumed multiplier!**) to produce a
   continuous linear functional `μ : StrongDual ℝ C(K, ℝ)` (representing a nonnegative Radon
   measure by Riesz–Markov–Kakutani) satisfying:
   - **Sign condition:** `∀ φ, (∀ x, 0 ≤ φ x) → 0 ≤ μ φ`;
   - **Complementary slackness:** `μ (ψ - S ū) = 0`;
   - **Inactive-set vanishing:** `∀ φ, (∀ x, |φ x| ≤ M (ψ x - S ū x)) → μ φ = 0`;
   - **Exact stationarity:** `∀ h : U, ⟪Q ū - y_d, Q h⟫_Y + α ⟪ū, h⟫_U + μ (S h) = 0`!
3. **Exact Riesz–Hilbert adjoint representation (`casas_adjoint_system`)**:
   extracts `p ∈ U` with `p + α • ū = 0` and `∀ h, ⟪p, h⟫_U = ⟪Q ū - y_d, Q h⟫_Y + μ (S h)`.
4. **Sharp active-constraint Dirac-measure benchmark (`dirac_active_constraint_kkt`)**:
   exact witness on `K = [0, 1]` where the unique multiplier is the Dirac mass `μ = δ₀`
   (positive, `δ₀ 1 = 1 > 0`, `supp δ₀ = {0}`, exact complementary slackness and stationarity)!

## References

* [casasm1986]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace

namespace OptimizationDynamics.OptimalControl.StateConstrainedElliptic

section AbstractCasasKKT

variable {K U Y : Type*}
  [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Pointwise state-constrained feasible set `{ u ∈ U | ∀ x ∈ K, S u x ≤ ψ x }`. -/
def stateFeasible (S : U →L[ℝ] C(K, ℝ)) (ψ : C(K, ℝ)) : Set U :=
  { u : U | ∀ x : K, S u x ≤ ψ x }

/-- Quadratic tracking-plus-Tikhonov objective `½ ‖Q u - y_d‖² + (α / 2) ‖u‖²`. -/
def stateTrackingObj (Q : U →L[ℝ] Y) (y_d : Y) (α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖Q u - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2

omit [CompactSpace K] [CompleteSpace U] in
lemma convex_stateFeasible (S : U →L[ℝ] C(K, ℝ)) (ψ : C(K, ℝ)) :
    Convex ℝ (stateFeasible S ψ) := by
  intro u hu v hv a b ha hb hab x
  have hS : S (a • u + b • v) x = a * S u x + b * S v x := by
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hS]
  calc a * S u x + b * S v x ≤ a * ψ x + b * ψ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hu x) ha) (mul_le_mul_of_nonneg_left (hv x) hb)
    _ = (a + b) * ψ x := by ring
    _ = ψ x := by rw [hab, one_mul]

omit [CompactSpace K] [CompleteSpace U] in
lemma isClosed_stateFeasible (S : U →L[ℝ] C(K, ℝ)) (ψ : C(K, ℝ)) :
    IsClosed (stateFeasible S ψ) := by
  have heq : stateFeasible S ψ = ⋂ x : K, { u : U | S u x ≤ ψ x } := by
    ext u; simp [stateFeasible]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const
  exact (ContinuousMap.evalCLM ℝ x).continuous.comp S.continuous

omit [CompactSpace K] in
/-- **Unconditional existence, uniqueness, and first-order VI** for state-constrained
Hilbert-space tracking control with `α > 0`.
Adapted from [casasm1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite casasm1986 "Section 2" (relation := adapted)]
theorem state_constrained_exists_unique (S : U →L[ℝ] C(K, ℝ)) (Q : U →L[ℝ] Y)
    (y_d : Y) {α : ℝ} (hα : 0 < α) (ψ : C(K, ℝ)) (hne : (stateFeasible S ψ).Nonempty) :
    ∃ uBar ∈ stateFeasible S ψ,
      (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
      (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
        u = uBar) ∧
      (∀ u ∈ stateFeasible S ψ,
        0 ≤ ⟪Q uBar - y_d, Q (u - uBar)⟫_ℝ + α * ⟪uBar, u - uBar⟫_ℝ) := by
  let H := WithLp 2 (Y × U)
  let e : U →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ (WithLp.equiv 2 (Y × U)).symm (Q u, Real.sqrt α • u)
        map_add' := fun u v ↦ by
          change (WithLp.equiv 2 (Y × U)).symm (Q (u + v), Real.sqrt α • (u + v)) = _
          rw [map_add, smul_add]; rfl
        map_smul' := fun r u ↦ by
          change (WithLp.equiv 2 (Y × U)).symm (Q (r • u), Real.sqrt α • (r • u)) = _
          rw [map_smul, smul_comm]; rfl }
      (Real.sqrt (‖Q‖ ^ 2 + α))
      (fun u ↦ by
        let z : H := (WithLp.equiv 2 (Y × U)).symm (Q u, Real.sqrt α • u)
        change ‖z‖ ≤ Real.sqrt (‖Q‖ ^ 2 + α) * ‖u‖
        have hsq : ‖z‖ ^ 2 = ‖Q u‖ ^ 2 + α * ‖u‖ ^ 2 := by
          have h1 := WithLp.prod_norm_sq_eq_of_L2 z
          have hfst : z.fst = Q u := rfl
          have hsnd : z.snd = Real.sqrt α • u := rfl
          rw [hfst, hsnd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), mul_pow,
            Real.sq_sqrt hα.le] at h1
          exact h1
        have hle : ‖z‖ ^ 2 ≤ (Real.sqrt (‖Q‖ ^ 2 + α) * ‖u‖) ^ 2 := by
          rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
          have hQ := Q.le_opNorm u
          have hQ2 : ‖Q u‖ ^ 2 ≤ (‖Q‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
          nlinarith
        have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
        have hr_nn : 0 ≤ Real.sqrt (‖Q‖ ^ 2 + α) * ‖u‖ :=
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
        nlinarith)
  let target : H := (WithLp.equiv 2 (Y × U)).symm (y_d, 0)
  have hnorm_sq : ∀ u : U, ‖e u - target‖ ^ 2 = 2 * stateTrackingObj Q y_d α u := fun u ↦ by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (e u - target)
    have hfst : (e u - target).fst = Q u - y_d := rfl
    have hsnd : (e u - target).snd = Real.sqrt α • u := by
      change Real.sqrt α • u - 0 = Real.sqrt α • u; exact sub_zero _
    rw [hfst, hsnd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), mul_pow,
      Real.sq_sqrt hα.le] at h1
    rw [h1]; unfold stateTrackingObj; ring
  have hcoerc : ∀ u : U, Real.sqrt α * ‖u‖ ≤ ‖e u‖ := fun u ↦ by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (e u)
    have hfst : (e u).fst = Q u := rfl
    have hsnd : (e u).snd = Real.sqrt α • u := rfl
    rw [hfst, hsnd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), mul_pow,
      Real.sq_sqrt hα.le] at h1
    have h2 : (Real.sqrt α * ‖u‖) ^ 2 = α * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le]
    nlinarith [sq_nonneg ‖Q u‖, norm_nonneg (e u), norm_nonneg u, Real.sqrt_nonneg α]
  let img : Set H := e '' stateFeasible S ψ
  have himg_ne : img.Nonempty := hne.image e
  have himg_conv : Convex ℝ img := (convex_stateFeasible S ψ).linear_image e.toLinearMap
  have himg_closed : IsClosed img := by
    rw [← isSeqClosed_iff_isClosed]
    intro z zLim hz hlim
    choose u hu heu using hz
    have hcauchy_z : CauchySeq z := hlim.cauchySeq
    have hcauchy_u : CauchySeq u := by
      rw [Metric.cauchySeq_iff] at hcauchy_z ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_z (Real.sqrt α * ε) (mul_pos (Real.sqrt_pos.mpr hα) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 : Real.sqrt α * ‖u m - u n‖ ≤ ‖z m - z n‖ := by
        rw [← heu m, ← heu n, ← map_sub]; exact hcoerc _
      have h2 : ‖z m - z n‖ < Real.sqrt α * ε := by
        rw [← dist_eq_norm]; exact hN m hm n hn
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2) (Real.sqrt_nonneg α)
    obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hcauchy_u
    refine ⟨uLim, (isClosed_stateFeasible S ψ).mem_of_tendsto huLim (Eventually.of_forall hu), ?_⟩
    have he_tend : Tendsto (fun n ↦ e (u n)) atTop (𝓝 (e uLim)) :=
      e.continuous.continuousAt.tendsto.comp huLim
    have he_eq : (fun n ↦ e (u n)) = z := funext heu
    rw [he_eq] at he_tend
    exact tendsto_nhds_unique he_tend hlim
  obtain ⟨zBar, hzBar_mem, hzBar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex himg_ne himg_closed.isComplete himg_conv target
  obtain ⟨uBar, huBar, rfl⟩ := hzBar_mem
  have hbdd : BddBelow (Set.range fun w : img ↦ ‖target - (w : H)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hmin : ∀ u ∈ stateFeasible S ψ,
      stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u := fun u hu ↦ by
    have h1 : ‖target - e uBar‖ ≤ ‖target - e u‖ :=
      (hzBar_min).trans_le (ciInf_le hbdd ⟨e u, u, hu, rfl⟩)
    have h2 : ‖e uBar - target‖ ^ 2 ≤ ‖e u - target‖ ^ 2 := by
      rw [norm_sub_rev (e uBar) target, norm_sub_rev (e u) target]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hnorm_sq uBar, hnorm_sq u] at h2; linarith
  have huniq : ∀ u ∈ stateFeasible S ψ,
      stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar → u = uBar := fun u hu heq ↦ by
    have hmid_mem : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uBar ∈ stateFeasible S ψ :=
      convex_stateFeasible S ψ hu huBar (by norm_num) (by norm_num) (by norm_num)
    have hmid_le := hmin _ hmid_mem
    have hpara : stateTrackingObj Q y_d α ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uBar) +
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖Q (u - uBar)‖ ^ 2 + (α / 2) * ‖u - uBar‖ ^ 2) =
        (1 / 2 : ℝ) * stateTrackingObj Q y_d α u +
          (1 / 2 : ℝ) * stateTrackingObj Q y_d α uBar := by
      unfold stateTrackingObj
      have hQ1 : Q ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uBar) - y_d =
          (1 / 2 : ℝ) • ((Q u - y_d) + (Q uBar - y_d)) := by
        rw [map_add, map_smul, map_smul]; module
      have hQ2 : (Q u - y_d) - (Q uBar - y_d) = Q (u - uBar) := by rw [map_sub]; abel
      have hpQ := parallelogram_law_with_norm ℝ (Q u - y_d) (Q uBar - y_d)
      have hpU := parallelogram_law_with_norm ℝ u uBar
      have hnu : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uBar‖ ^ 2 = (1 / 4 : ℝ) * ‖u + uBar‖ ^ 2 := by
        rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
      have hnQ : ‖Q ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uBar) - y_d‖ ^ 2 =
          (1 / 4 : ℝ) * ‖(Q u - y_d) + (Q uBar - y_d)‖ ^ 2 := by
        rw [hQ1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
      rw [hQ2] at hpQ
      rw [hnQ, hnu]
      nlinarith [hpQ, hpU]
    have hnorm0 : ‖u - uBar‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖Q (u - uBar)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - uBar)]))
  have hvi : ∀ u ∈ stateFeasible S ψ,
      0 ≤ ⟪Q uBar - y_d, Q (u - uBar)⟫_ℝ + α * ⟪uBar, u - uBar⟫_ℝ := fun u hu ↦ by
    by_contra hneg; push Not at hneg
    set d : U := u - uBar
    set g : ℝ := ⟪Q uBar - y_d, Q d⟫_ℝ + α * ⟪uBar, d⟫_ℝ
    set A : ℝ := (1 / 2 : ℝ) * (‖Q d‖ ^ 2 + α * ‖d‖ ^ 2)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    let t : ℝ := min 1 ((-g) / (2 * (A + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hmem_t : (1 - t) • uBar + t • u ∈ stateFeasible S ψ :=
      convex_stateFeasible S ψ huBar hu (by linarith) ht_pos.le (by ring)
    have hval := hmin _ hmem_t
    have heq_t : stateTrackingObj Q y_d α ((1 - t) • uBar + t • u) -
        stateTrackingObj Q y_d α uBar = t * g + t ^ 2 * A := by
      have hlin : (1 - t) • uBar + t • u = uBar + t • d := by dsimp only [d]; module
      rw [hlin]
      unfold stateTrackingObj
      have hQeq : Q (uBar + t • d) - y_d = (Q uBar - y_d) + t • Q d := by
        rw [map_add, map_smul]; abel
      rw [hQeq, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
        real_inner_smul_right, real_inner_smul_right, Real.norm_of_nonneg ht_pos.le]
      dsimp only [g, A]; ring
    have ht_neg : t * g + t ^ 2 * A < 0 := by
      have h1 : t * (A + 1) ≤ (-g) / 2 := by
        have := (le_div_iff₀ (by linarith : 0 < 2 * (A + 1))).mp
          (min_le_right 1 ((-g) / (2 * (A + 1))))
        linarith
      nlinarith
    linarith
  exact ⟨uBar, huBar, hmin, huniq, hvi⟩

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Casas (1986) Theorem 4.1 — KKT existence with positive Radon measure multiplier `μ ∈ C(K)*`**:
under the Slater constraint qualification `∃ u_s : U, ∀ x : K, S u_s x < ψ x`, applies
`geometric_hahn_banach_open` in `C(K, ℝ) × ℝ` (**zero assumed multiplier!**) to produce a
continuous linear functional `μ : StrongDual ℝ C(K, ℝ)` (a nonnegative Radon measure via
Riesz–Markov–Kakutani) such that:
1. **Sign condition:** `∀ φ : C(K, ℝ), (∀ x : K, 0 ≤ φ x) → 0 ≤ μ φ`;
2. **Complementary slackness:** `μ (ψ - S uBar) = 0`;
3. **Inactive-set vanishing (`supp μ ⊆ {S uBar = ψ}`):**
   `∀ φ : C(K, ℝ), ∀ M : ℝ, (∀ x : K, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0`;
4. **Exact stationarity:** `∀ h : U, ⟪Q uBar - y_d, Q h⟫_ℝ + α * ⟪uBar, h⟫_ℝ + μ (S h) = 0`.
Adapted from [casasm1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite casasm1986 "Theorem 4.1" (relation := adapted)]
theorem casas_kkt_measure_multiplier (S : U →L[ℝ] C(K, ℝ)) (Q : U →L[ℝ] Y)
    (y_d : Y) {α : ℝ} (ψ : C(K, ℝ))
    {uBar : U} (huBar : uBar ∈ stateFeasible S ψ)
    (hvi : ∀ u ∈ stateFeasible S ψ,
      0 ≤ ⟪Q uBar - y_d, Q (u - uBar)⟫_ℝ + α * ⟪uBar, u - uBar⟫_ℝ)
    (hslater : ∃ u_s : U, ∀ x : K, S u_s x < ψ x) :
    ∃ μ : StrongDual ℝ C(K, ℝ),
      (∀ φ : C(K, ℝ), (∀ x : K, 0 ≤ φ x) → 0 ≤ μ φ) ∧
      μ (ψ - S uBar) = 0 ∧
      (∀ (φ : C(K, ℝ)) (M : ℝ), (∀ x : K, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0) ∧
      (∀ h : U, ⟪Q uBar - y_d, Q h⟫_ℝ + α * ⟪uBar, h⟫_ℝ + μ (S h) = 0) := by
  let g : U → ℝ := fun h ↦ ⟪Q uBar - y_d, Q h⟫_ℝ + α * ⟪uBar, h⟫_ℝ
  have hg_add : ∀ h₁ h₂, g (h₁ + h₂) = g h₁ + g h₂ := fun h₁ h₂ ↦ by
    dsimp only [g]; rw [map_add, inner_add_right, inner_add_right]; ring
  have hg_smul : ∀ (r : ℝ) h, g (r • h) = r * g h := fun r h ↦ by
    dsimp only [g]; rw [map_smul, real_inner_smul_right, real_inner_smul_right]; ring
  -- Disjoint convex sets in `C(K, ℝ) × ℝ`: `A` open negative cone, `B` affine feasible-grad image.
  let A : Set (C(K, ℝ) × ℝ) := { p | (∀ x : K, p.1 x < 0) ∧ p.2 < 0 }
  let B : Set (C(K, ℝ) × ℝ) := { p | ∃ u : U, p = (S u - ψ, g (u - uBar)) }
  have hA_conv : Convex ℝ A := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun x ↦ ?_, ?_⟩
    · change a * p.1 x + b * q.1 x < 0
      rcases ha.eq_or_lt with rfl | hap
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hq.1 x
      · have h1 := mul_lt_mul_of_pos_left (hp.1 x) hap
        have h2 := mul_le_mul_of_nonneg_left (hq.1 x).le hb
        linarith
    · change a * p.2 + b * q.2 < 0
      rcases ha.eq_or_lt with rfl | hap
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hq.2
      · have h1 := mul_lt_mul_of_pos_left hp.2 hap
        have h2 := mul_le_mul_of_nonneg_left hq.2.le hb
        linarith
  have hA_open : IsOpen A := by
    have h1 : IsOpen { φ : C(K, ℝ) | ∀ x : K, φ x < 0 } := by
      rw [Metric.isOpen_iff]
      intro φ hφ
      by_cases hK : IsEmpty K
      · exact ⟨1, zero_lt_one, fun _ _ x ↦ hK.elim x⟩
      · have hKne : (Set.univ : Set K).Nonempty := by
          rw [not_isEmpty_iff] at hK; exact Set.univ_nonempty
        obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn hKne φ.continuous.continuousOn
        refine ⟨-(φ x₀), by linarith [hφ x₀], fun χ hχ x ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hχ
        have hpt : |χ x - φ x| ≤ ‖χ - φ‖ := ContinuousMap.norm_coe_le_norm (χ - φ) x
        have hmax : φ x ≤ φ x₀ := hx₀ trivial
        linarith [(abs_le.mp hpt).2]
    exact h1.prod (isOpen_lt continuous_id continuous_const)
  have hB_conv : Convex ℝ B := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ hab
    refine ⟨a • u + b • v, Prod.ext ?_ ?_⟩
    · change a • (S u - ψ) + b • (S v - ψ) = S (a • u + b • v) - ψ
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      have hψ : a • ψ + b • ψ = ψ := by rw [← add_smul, hab, one_smul]
      calc a • S u - a • ψ + (b • S v - b • ψ)
          = a • S u + b • S v - (a • ψ + b • ψ) := by abel
        _ = a • S u + b • S v - ψ := by rw [hψ]
    · change a * g (u - uBar) + b * g (v - uBar) = g (a • u + b • v - uBar)
      have hlin : a • u + b • v - uBar = a • (u - uBar) + b • (v - uBar) := by
        rw [smul_sub, smul_sub]
        have hu' : a • uBar + b • uBar = uBar := by rw [← add_smul, hab, one_smul]
        calc a • u + b • v - uBar
            = a • u + b • v - (a • uBar + b • uBar) := by rw [hu']
          _ = a • u - a • uBar + (b • v - b • uBar) := by abel
      rw [hlin, hg_add, hg_smul, hg_smul]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨hφ, hr⟩ ⟨u, rfl⟩
    have huF : u ∈ stateFeasible S ψ := fun x ↦ by
      have : S u x - ψ x < 0 := hφ x
      linarith
    linarith [hvi u huF]
  obtain ⟨Λ, γ, hA_lt, hB_ge⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hdisj
  let μ₀ : StrongDual ℝ C(K, ℝ) := Λ.comp (ContinuousLinearMap.inl ℝ C(K, ℝ) ℝ)
  let τ : ℝ := Λ (0, 1)
  have hΛ_eq : ∀ (φ : C(K, ℝ)) (r : ℝ), Λ (φ, r) = μ₀ φ + τ * r := fun φ r ↦ by
    have hsplit : (φ, r) = (φ, (0 : ℝ)) + r • ((0 : C(K, ℝ)), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul, mul_comm τ r]
    rfl
  -- Cone scaling on `A`.
  have hA_cone_le : ∀ (φ : C(K, ℝ)) (r : ℝ), (∀ x, φ x < 0) → r < 0 → μ₀ φ + τ * r ≤ 0 :=
    fun φ r hφ hr ↦ by
      by_contra hpos; push Not at hpos
      let t : ℝ := max 1 ((|γ| + 1) / (μ₀ φ + τ * r))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmem : (t • φ, t * r) ∈ A :=
        ⟨fun x ↦ mul_neg_of_pos_of_neg ht_pos (hφ x), mul_neg_of_pos_of_neg ht_pos hr⟩
      have hlt := hA_lt _ hmem
      rw [hΛ_eq, map_smul, smul_eq_mul] at hlt
      have hge : |γ| + 1 ≤ t * (μ₀ φ + τ * r) := by
        have := (div_le_iff₀ hpos).mp (le_max_right 1 ((|γ| + 1) / (μ₀ φ + τ * r)))
        linarith
      linarith [le_abs_self γ]
  have hγ_nn : 0 ≤ γ := by
    by_contra hneg; push Not at hneg
    let t : ℝ := min 1 ((-γ) / (2 * (|μ₀ (ContinuousMap.const K 1) + τ| + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have hmem : (-(t • ContinuousMap.const K (1 : ℝ)), -t) ∈ A :=
      ⟨fun _ ↦ by change -(t * 1) < 0; linarith, by linarith⟩
    have hlt := hA_lt _ hmem
    rw [hΛ_eq, map_neg, map_smul, smul_eq_mul] at hlt
    have hbd : t * |μ₀ (ContinuousMap.const K 1) + τ| ≤ (-γ) / 2 := by
      have := (le_div_iff₀ (by positivity :
        0 < 2 * (|μ₀ (ContinuousMap.const K 1) + τ| + 1))).mp
          (min_le_right 1 ((-γ) / (2 * (|μ₀ (ContinuousMap.const K 1) + τ| + 1))))
      nlinarith
    have hlow : -(|μ₀ (ContinuousMap.const K 1) + τ| * t) ≤
        -(t * μ₀ (ContinuousMap.const K 1)) + τ * -t := by
      have := le_abs_self (μ₀ (ContinuousMap.const K 1) + τ)
      nlinarith
    linarith
  -- Sign condition: `φ ≥ 0 ⇒ μ₀ φ ≥ 0`.
  have hμ₀_pos : ∀ φ : C(K, ℝ), (∀ x : K, 0 ≤ φ x) → 0 ≤ μ₀ φ := fun φ hφ ↦ by
    by_contra hneg; push Not at hneg
    let c : ℝ := |μ₀ (ContinuousMap.const K 1) + τ| + 1
    let ε : ℝ := (-μ₀ φ) / (2 * c)
    have hε_pos : 0 < ε := div_pos (by linarith) (by dsimp only [c]; positivity)
    have hle := hA_cone_le (-(φ + ε • ContinuousMap.const K 1)) (-ε)
      (fun x ↦ by change -(φ x + ε * 1) < 0; linarith [hφ x]) (by linarith)
    rw [map_neg, map_add, map_smul, smul_eq_mul] at hle
    have hεc : ε * (μ₀ (ContinuousMap.const K 1) + τ) ≤ (-μ₀ φ) / 2 := by
      have hc_eq : ε * c = (-μ₀ φ) / 2 := by
        dsimp only [ε]; field_simp [show c ≠ 0 by dsimp only [c]; positivity]
      have : μ₀ (ContinuousMap.const K 1) + τ ≤ c := by
        dsimp only [c]; linarith [le_abs_self (μ₀ (ContinuousMap.const K 1) + τ)]
      nlinarith
    linarith
  -- Slater implies `0 < τ`.
  have hτ_pos : 0 < τ := by
    have hτ_nn : 0 ≤ τ := by
      by_contra hneg; push Not at hneg
      let c : ℝ := |μ₀ (ContinuousMap.const K 1)| + 1
      let ε : ℝ := (-τ) / (2 * c)
      have hε_pos : 0 < ε := div_pos (by linarith) (by dsimp only [c]; positivity)
      have hle := hA_cone_le (-(ε • ContinuousMap.const K 1)) (-1)
        (fun _ ↦ by change -(ε * 1) < 0; linarith) (by norm_num)
      rw [map_neg, map_smul, smul_eq_mul] at hle
      have hεc : ε * μ₀ (ContinuousMap.const K 1) ≤ (-τ) / 2 := by
        have hc_eq : ε * c = (-τ) / 2 := by
          dsimp only [ε]; field_simp [show c ≠ 0 by dsimp only [c]; positivity]
        have : μ₀ (ContinuousMap.const K 1) ≤ c := by
          dsimp only [c]; linarith [le_abs_self (μ₀ (ContinuousMap.const K 1))]
        nlinarith
      linarith
    rcases eq_or_lt_of_le hτ_nn with hτ0 | hpos
    · obtain ⟨u_s, hus⟩ := hslater
      have hB_s := hB_ge _ ⟨u_s, rfl⟩
      rw [hΛ_eq, ← hτ0, zero_mul, add_zero] at hB_s
      have hA_s := hA_lt (S u_s - ψ, -1) ⟨fun x ↦ sub_neg.mpr (hus x), by norm_num⟩
      rw [hΛ_eq, ← hτ0, zero_mul, add_zero] at hA_s
      linarith
    · exact hpos
  let μ : StrongDual ℝ C(K, ℝ) := τ⁻¹ • μ₀
  have hμ_pos : ∀ φ : C(K, ℝ), (∀ x : K, 0 ≤ φ x) → 0 ≤ μ φ := fun φ hφ ↦ by
    change 0 ≤ τ⁻¹ * μ₀ φ
    exact mul_nonneg (inv_nonneg.mpr hτ_pos.le) (hμ₀_pos φ hφ)
  have hcomp_slack : μ (ψ - S uBar) = 0 := by
    have hnn : 0 ≤ μ (ψ - S uBar) := hμ_pos _ (fun x ↦ sub_nonneg.mpr (huBar x))
    have hB0 := hB_ge _ ⟨uBar, rfl⟩
    have hg0 : g (uBar - uBar) = 0 := by dsimp only [g]; simp
    rw [hΛ_eq, hg0, mul_zero, add_zero] at hB0
    have hneg : μ₀ (S uBar - ψ) = -μ₀ (ψ - S uBar) := by
      rw [show S uBar - ψ = -(ψ - S uBar) by abel, map_neg]
    have hle : μ (ψ - S uBar) ≤ 0 := by
      change τ⁻¹ * μ₀ (ψ - S uBar) ≤ 0
      have : μ₀ (ψ - S uBar) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ_pos.le) this
    linarith
  have hsupp : ∀ (φ : C(K, ℝ)) (M : ℝ),
      (∀ x : K, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0 := fun φ M hM ↦ by
    have h1 : 0 ≤ μ (M • (ψ - S uBar) - φ) := hμ_pos _ fun x ↦ by
      have := (abs_le.mp (hM x)).2
      change 0 ≤ M * (ψ x - S uBar x) - φ x; linarith
    have h2 : 0 ≤ μ (M • (ψ - S uBar) + φ) := hμ_pos _ fun x ↦ by
      have := (abs_le.mp (hM x)).1
      change 0 ≤ M * (ψ x - S uBar x) + φ x; linarith
    rw [map_sub, map_smul, smul_eq_mul, hcomp_slack, mul_zero, zero_sub] at h1
    rw [map_add, map_smul, smul_eq_mul, hcomp_slack, mul_zero, zero_add] at h2
    linarith
  have hstat : ∀ h : U, ⟪Q uBar - y_d, Q h⟫_ℝ + α * ⟪uBar, h⟫_ℝ + μ (S h) = 0 := fun h ↦ by
    have hge_all : ∀ s : ℝ, 0 ≤ s * (μ (S h) + g h) := fun s ↦ by
      have hBs := hB_ge _ ⟨uBar + s • h, rfl⟩
      rw [hΛ_eq, add_sub_cancel_left, hg_smul] at hBs
      have hS : S (uBar + s • h) - ψ = s • S h + (S uBar - ψ) := by
        rw [map_add, map_smul]; abel
      have hμ0_cs : μ₀ (S uBar - ψ) = 0 := by
        have h1 : τ⁻¹ * μ₀ (ψ - S uBar) = 0 := hcomp_slack
        have h2 : μ₀ (ψ - S uBar) = 0 := by
          rcases mul_eq_zero.mp h1 with hinv | hz
          · exact absurd (inv_eq_zero.mp hinv) hτ_pos.ne'
          · exact hz
        rw [show S uBar - ψ = -(ψ - S uBar) by abel, map_neg, h2, neg_zero]
      rw [hS, map_add, map_smul, smul_eq_mul, hμ0_cs, add_zero] at hBs
      have hτ_ineq : 0 ≤ s * (μ₀ (S h) + τ * g h) := by linarith
      have hdiv := mul_le_mul_of_nonneg_left hτ_ineq (inv_nonneg.mpr hτ_pos.le)
      have heq : τ⁻¹ * (s * (μ₀ (S h) + τ * g h)) = s * (μ (S h) + g h) := by
        change τ⁻¹ * (s * (μ₀ (S h) + τ * g h)) = s * (τ⁻¹ * μ₀ (S h) + g h)
        field_simp [hτ_pos.ne']
      linarith
    have hpos := hge_all 1
    have hneg := hge_all (-1)
    dsimp only [g] at hpos hneg
    linarith
  exact ⟨μ, hμ_pos, hcomp_slack, hsupp, hstat⟩

omit [CompactSpace K] in
/-- **Exact Riesz–Hilbert adjoint system (Casas 1986)**:
extracts the unique adjoint element `p ∈ U` satisfying `p + α • uBar = 0` and
`∀ h : U, ⟪p, h⟫_U = ⟪Q uBar - y_d, Q h⟫_Y + μ (S h)`.
Adapted from [casasm1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite casasm1986 "Theorem 4.1" (relation := adapted)]
theorem casas_adjoint_system (S : U →L[ℝ] C(K, ℝ)) (Q : U →L[ℝ] Y)
    (y_d : Y) {α : ℝ} (uBar : U) (μ : StrongDual ℝ C(K, ℝ))
    (hstat : ∀ h : U, ⟪Q uBar - y_d, Q h⟫_ℝ + α * ⟪uBar, h⟫_ℝ + μ (S h) = 0) :
    ∃ p : U, p + α • uBar = 0 ∧
      ∀ h : U, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + μ (S h) := by
  let p : U := Q.adjoint (Q uBar - y_d) + (InnerProductSpace.toDual ℝ U).symm (μ.comp S)
  have hp : ∀ h : U, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + μ (S h) := fun h ↦ by
    dsimp only [p]
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨p, ?_, hp⟩
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_zero_left, inner_add_left, real_inner_smul_left, hp h]
  linarith [hstat h]

end AbstractCasasKKT

section DiracMeasureBenchmark

/-- **Sharp active-constraint benchmark with exact Dirac-measure multiplier `μ = δ₀`**
on `K = [0, 1]`: `min_{u ∈ ℝ} ½ (u - 1)² + ½ u²` subject to `u ≤ x` for all `x ∈ [0, 1]`.
The unique optimum is `uBar = 0` (active at `x* = 0`), and the exact multiplier is the Dirac
mass `δ₀ := ContinuousMap.evalCLM ℝ ⟨0, ...⟩` (positive, `δ₀ 1 = 1 > 0`, `supp δ₀ = {0}`,
exact complementary slackness and stationarity!).
Adapted from [casasm1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite casasm1986 "Section 4" (relation := adapted)]
theorem dirac_active_constraint_kkt :
    let x0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let δ₀ : StrongDual ℝ C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.evalCLM ℝ x0
    let S : ℝ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun u ↦ ContinuousMap.const _ u
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        (fun u ↦ by
          rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
          intro _; exact le_rfl)
    let ψ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
    (∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ δ₀ φ) ∧
    δ₀ (ContinuousMap.const _ 1) = 1 ∧
    δ₀ (ψ - S 0) = 0 ∧
    (∀ φ : C(Icc (0 : ℝ) 1, ℝ), φ x0 = 0 → δ₀ φ = 0) ∧
    (∀ h : ℝ, ((0 : ℝ) - 1) * h + (1 : ℝ) * 0 * h + δ₀ (S h) = 0) := by
  refine ⟨fun φ hφ ↦ hφ ⟨0, le_rfl, zero_le_one⟩, rfl, by simp, fun _ h ↦ h, fun h ↦ ?_⟩
  simp only [LinearMap.mkContinuous_apply, ContinuousMap.evalCLM_apply]
  change (0 - 1) * h + 1 * 0 * h + h = 0
  ring

end DiracMeasureBenchmark

end OptimizationDynamics.OptimalControl.StateConstrainedElliptic
