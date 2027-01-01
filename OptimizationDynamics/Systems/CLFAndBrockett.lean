/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Lyapunov.StabilityHierarchy
public import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Meta.Provenance

/-!
# Artstein–Sontag Control Lyapunov Functions and Brockett's Obstruction

1. **`ControlAffineSystem H U`**: control-affine nonlinear system `ẋ = f(x) + g(x) u` on
   arbitrary real Hilbert spaces `H, U`, with Lie drift `L_f V(x) = ⟪∇V(x), f(x)⟫` and control
   Lie derivative `L_g V(x) = (g(x))† ∇V(x)`.
2. **Sontag's universal CLF feedback (`sontagFeedback`, `sontag_universal_clf_stabilizer`)**:
   proves strict Lyapunov decrease on `H \ {0}`, `C^n` smoothness on `H \ {0}` (using the
   rationalized analytic formula `β / (√(a² + β²) - a)` near `a < 0, β = 0`), and continuity at
   the origin under the small-control property (`HasSmallControlProperty`).
3. **Bohl–Brouwer inward-field covering theorem (`brouwer_range_contains_ball_of_inward`)**:
   derived directly from `brouwer_fixedPoint` and Hilbert metric projection (zero degree theory).
4. **Brockett's necessary topological condition (`brockett_condition_three_of_convex_lyapunov`)**:
   for any continuous feedback stabilizer admitting a convex `C¹` strict Lyapunov function
   (including all quadratic Lyapunov functions `V(x) = ⟪x, P x⟫`, `P ≻ 0`), the image
   `f(B(0, ε) × B(0, ε))` contains a neighborhood of `0` for every `ε > 0`.
   *(Milestone 2 upgrade: general non-convex `V` once Brouwer degree is formalized.)*
5. **Nonholonomic Brockett integrator (`brockettIntegrator`)**: explicitly misses `(0, 0, δ)` for
   all `δ ≠ 0`, ruling out any continuous stabilizer with a convex `C¹` strict Lyapunov function.

## References
* `[sontag1995]`, `[sontag1998]`, `[khalil2002]`
* **BibTeX collision note:** existing `sontag1989` in `docs/references.bib` is *Smooth Stabilization
  Implies Coprime Factorization* (IEEE TAC 1989), **not** Sontag's universal CLF formula paper.
* Missing keys for integrator: `sontag1989universal` (SCL 13(2):117–123, 1989), `artstein1983`,
  `brockett1983`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

/-! ### Part 1: Control-affine systems and Sontag's universal CLF formula -/

section ControlAffineCLF

/-- A control-affine nonlinear system `ẋ = f(x) + g(x) u` on real Hilbert spaces `H, U`. -/
structure ControlAffineSystem (H U : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  /-- Drift vector field `f : H → H`. -/
  f : H → H
  /-- Control input operator `g : H → (U →L[ℝ] H)`. -/
  g : H → (U →L[ℝ] H)

variable {H U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace ControlAffineSystem

variable (sys : ControlAffineSystem H U)

/-- Lie derivative of `V` along the drift `f`: `L_f V(x) = ⟪∇V(x), f(x)⟫`. -/
def lieDrift (gradV : H → H) (x : H) : ℝ :=
  ⟪gradV x, sys.f x⟫_ℝ

/-- Adjoint Lie derivative of `V` along the control map `g`: `L_g V(x) = (g(x))† ∇V(x) ∈ U`. -/
noncomputable def lieControl (gradV : H → H) (x : H) : U :=
  (sys.g x).adjoint (gradV x)

theorem inner_lieControl_eq (gradV : H → H) (x : H) (u : U) :
    ⟪sys.lieControl gradV x, u⟫_ℝ = ⟪gradV x, sys.g x u⟫_ℝ := by
  simp only [lieControl]
  exact ContinuousLinearMap.adjoint_inner_left (sys.g x) u (gradV x)

theorem lieDeriv_closedLoop (gradV : H → H) (x : H) (u : U) :
    ⟪gradV x, sys.f x + sys.g x u⟫_ℝ =
      sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ := by
  rw [inner_add_right, sys.inner_lieControl_eq]; rfl

/-- Artstein–Sontag Control Lyapunov Function (CLF) condition for `sys`. -/
structure IsCLF (V : H → ℝ) (gradV : H → H) : Prop where
  /-- Positive definiteness at the origin. -/
  pos_def : V 0 = 0 ∧ ∀ x, x ≠ 0 → 0 < V x
  /-- Vanishing gradient at the origin. -/
  grad_zero : gradV 0 = 0
  /-- Strict drift decrease wherever the control cannot act on `V`. -/
  clf_cond : ∀ x, x ≠ 0 → sys.lieControl gradV x = 0 → sys.lieDrift gradV x < 0

/-- Small-control property (SCP) at the origin. -/
def HasSmallControlProperty (gradV : H → H) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, x ≠ 0 → ‖x‖ < δ →
    ∃ u : U, ‖u‖ < ε ∧ sys.lieDrift gradV x + ⟪sys.lieControl gradV x, u⟫_ℝ < 0

end ControlAffineSystem

/-- Sontag's universal scalar coefficient `φ(a, β) = (a + √(a² + β²)) / β` (`0` at `β = 0`). -/
noncomputable def sontagScalar (a β : ℝ) : ℝ :=
  if β = 0 then 0 else (a + Real.sqrt (a ^ 2 + β ^ 2)) / β

/-- Sontag's scalar coefficient is `C^n` on the open half-space union `{(a, β) | β > 0 ∨ a < 0}`
for every regularity order `n : WithTop ℕ∞` (including `n = ∞`). -/
theorem sontagScalar_contDiffAt {n : WithTop ℕ∞} {p : ℝ × ℝ} (hp : 0 < p.2 ∨ p.1 < 0) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ sontagScalar q.1 q.2) p := by
  rcases hp with hβ | ha
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hsm : ContDiffAt ℝ n
        (fun q : ℝ × ℝ ↦ (q.1 + Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) / q.2) p := by
      refine (contDiffAt_fst.add ?_).div contDiffAt_snd hβ.ne'
      exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hpos.ne'
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hβ] with q hq
    simp only [sontagScalar, hq.ne', ↓reduceIte]
  · have hdenom_pos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1 := by
      have : 0 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_nonneg _
      linarith
    have hpos_sq : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hsm : ContDiffAt ℝ n
        (fun q : ℝ × ℝ ↦ q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1)) p := by
      refine contDiffAt_snd.div ?_ hdenom_pos.ne'
      exact (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hpos_sq.ne').sub
        contDiffAt_fst
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ha] with q hq
    by_cases hq2 : q.2 = 0
    · simp [sontagScalar, hq2]
    · simp only [sontagScalar, hq2, ↓reduceIte]
      have hd : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1 := by
        linarith [Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
      rw [div_eq_div_iff hq2 hd.ne']
      have hsq : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith

/-- **Sontag's universal CLF feedback law** on arbitrary real Hilbert spaces `H, U`:
`k(x) = -((a(x) + √(a(x)² + ‖b(x)‖⁴)) / ‖b(x)‖²) • b(x)` for `b(x) ≠ 0`, and `0` when `b(x) = 0`. -/
noncomputable def sontagFeedback (sys : ControlAffineSystem H U) (gradV : H → H) (x : H) : U :=
  -(sontagScalar (sys.lieDrift gradV x) (‖sys.lieControl gradV x‖ ^ 2)) •
    sys.lieControl gradV x

@[simp] theorem sontagFeedback_zero (sys : ControlAffineSystem H U) (gradV : H → H)
    (hgrad0 : gradV 0 = 0) :
    sontagFeedback sys gradV 0 = 0 := by
  simp [sontagFeedback, ControlAffineSystem.lieControl, hgrad0]

/-- **Sontag's universal CLF stabilization theorem** on arbitrary real Hilbert spaces `H, U`:
1. Strict closed-loop Lyapunov decrease on `H \ {0}`.
2. `C^n` smoothness on `H \ {0}` whenever `f, g, gradV` are `C^n`.
3. Continuity at the origin under the small-control property (`HasSmallControlProperty`).

*(Adapted from Sontag 1989, `sontag1989universal`, SCL 13(2):117–123 — note that `sontag1989`
in `docs/references.bib` refers to a different IEEE TAC paper.)* -/
@[main_result, folklore]
theorem sontag_universal_clf_stabilizer (sys : ControlAffineSystem H U)
    (V : H → ℝ) (gradV : H → H) (hCLF : sys.IsCLF V gradV) :
    (∀ x, x ≠ 0 → ⟪gradV x, sys.f x + sys.g x (sontagFeedback sys gradV x)⟫_ℝ < 0) ∧
    (∀ {n : WithTop ℕ∞}, ContDiff ℝ n sys.f → ContDiff ℝ n sys.g → ContDiff ℝ n gradV →
      ContDiffOn ℝ n (sontagFeedback sys gradV) {0}ᶜ) ∧
    (sys.HasSmallControlProperty gradV →
      ContinuousAt (sys.lieControl gradV) 0 →
      ContinuousAt (sontagFeedback sys gradV) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: strict decrease on `H \ {0}`
    intro x hx
    rw [sys.lieDeriv_closedLoop]
    set a : ℝ := sys.lieDrift gradV x
    set b : U := sys.lieControl gradV x
    by_cases hb : b = 0
    · simp only [sontagFeedback, show sys.lieControl gradV x = 0 from hb, smul_zero,
        inner_zero_right, add_zero]
      exact hCLF.clf_cond x hx hb
    · have hβ_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
      have hcalc : a + ⟪b, -(sontagScalar a (‖b‖ ^ 2)) • b⟫_ℝ =
          -Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2) := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sontagScalar,
          ite_eq_right (fun h ↦ absurd h hβ_pos.ne')]
        field_simp [hβ_pos.ne']
        ring
      change a + ⟪b, -(sontagScalar a (‖b‖ ^ 2)) • b⟫_ℝ < 0
      rw [hcalc]
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))
  · -- Part 2: `C^n` smoothness on `H \ {0}`
    intro n hf hg hgradV x hx
    have hmem : x ∈ ({0}ᶜ : Set H) := hx
    have ha_cd : ContDiffAt ℝ n (sys.lieDrift gradV) x :=
      hgradV.contDiffAt.inner ℝ hf.contDiffAt
    have hb_cd : ContDiffAt ℝ n (sys.lieControl gradV) x := by
      let adjL : (U →L[ℝ] H) →L[ℝ] (H →L[ℝ] U) := {
        toFun := fun T ↦ T.adjoint
        map_add' := fun T₁ T₂ ↦ map_add _ T₁ T₂
        map_smul' := fun r T ↦ by
          simp [map_smulₛₗ (ContinuousLinearMap.adjoint : (U →L[ℝ] H) ≃ₗᵢ⋆[ℝ] (H →L[ℝ] U)) r T]
        cont := ContinuousLinearMap.adjoint.continuous
      }
      exact (adjL.contDiff.contDiffAt.comp x hg.contDiffAt).clm_apply hgradV.contDiffAt
    have hβ_cd : ContDiffAt ℝ n (fun z ↦ ‖sys.lieControl gradV z‖ ^ 2) x := by
      have heq : (fun z ↦ ‖sys.lieControl gradV z‖ ^ 2) =
          fun z ↦ ⟪sys.lieControl gradV z, sys.lieControl gradV z⟫_ℝ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact hb_cd.inner ℝ hb_cd
    have hp : 0 < ‖sys.lieControl gradV x‖ ^ 2 ∨ sys.lieDrift gradV x < 0 := by
      by_cases hb : sys.lieControl gradV x = 0
      · exact Or.inr (hCLF.clf_cond x hx hb)
      · exact Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hb))
    have hsc_cd : ContDiffAt ℝ n
        (fun z ↦ sontagScalar (sys.lieDrift gradV z) (‖sys.lieControl gradV z‖ ^ 2)) x :=
      (sontagScalar_contDiffAt hp).comp x (ha_cd.prodMk hβ_cd)
    exact (hsc_cd.neg.smul hb_cd).contDiffWithinAt
  · -- Part 3: continuity at `0` under the small-control property
    intro hscp hb_cont
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hscp (ε / 3) hε3
    have hb0 : sys.lieControl gradV 0 = 0 := by
      simp [ControlAffineSystem.lieControl, hCLF.grad_zero]
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hb_cont (ε / 3) hε3
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
    rw [sontagFeedback_zero sys gradV hCLF.grad_zero, dist_zero_right]
    by_cases hx0 : x = 0
    · subst hx0; simpa [sontagFeedback_zero sys gradV hCLF.grad_zero] using hε
    · have hx1 : ‖x‖ < δ₁ := by
        simpa [dist_zero_right] using hx.trans_le (min_le_left _ _)
      have hx2 : ‖sys.lieControl gradV x‖ < ε / 3 := by
        have := hδ₂ (hx.trans_le (min_le_right _ _))
        simpa [hb0, dist_zero_right] using this
      obtain ⟨u, hu_lt, hu_dec⟩ := hδ₁ x hx0 hx1
      set a : ℝ := sys.lieDrift gradV x
      set b : U := sys.lieControl gradV x
      by_cases hb : b = 0
      · simp [sontagFeedback, show sys.lieControl gradV x = 0 from hb, hε]
      · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have hβ_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hb_pos
        have ha_lt : a < (ε / 3) * ‖b‖ := by
          have hcs : -⟪b, u⟫_ℝ ≤ ‖b‖ * ‖u‖ := by
            calc -⟪b, u⟫_ℝ = ⟪b, -u⟫_ℝ := (inner_neg_right b u).symm
              _ ≤ ‖b‖ * ‖-u‖ := real_inner_le_norm b (-u)
              _ = ‖b‖ * ‖u‖ := by rw [norm_neg]
          have hmul : ‖b‖ * ‖u‖ < (ε / 3) * ‖b‖ := by nlinarith
          linarith
        have hsqrt_le : Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2) ≤ |a| + ‖b‖ ^ 2 := by
          have hrhs : 0 ≤ |a| + ‖b‖ ^ 2 := by positivity
          exact (Real.sqrt_le_iff).mpr ⟨hrhs, by nlinarith [sq_abs a, abs_nonneg a]⟩
        have hnum_nn : 0 ≤ a + Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2) := by
          have hsq : |a| ≤ Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (‖b‖ ^ 2)])
          linarith [neg_abs_le a]
        have hnum_le : a + Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2) ≤ 2 * (ε / 3) * ‖b‖ + ‖b‖ ^ 2 := by
          rcases le_or_gt a 0 with ha0 | ha0
          · rw [abs_of_nonpos ha0] at hsqrt_le; nlinarith
          · rw [abs_of_pos ha0] at hsqrt_le; nlinarith
        have hnorm_k : ‖sontagFeedback sys gradV x‖ =
            (a + Real.sqrt (a ^ 2 + (‖b‖ ^ 2) ^ 2)) / ‖b‖ := by
          simp only [sontagFeedback]
          change ‖-(sontagScalar a (‖b‖ ^ 2)) • b‖ = _
          rw [norm_smul, norm_neg, sontagScalar, ite_eq_right (fun h ↦ absurd h hβ_pos.ne'),
            Real.norm_of_nonneg (div_nonneg hnum_nn hβ_pos.le)]
          field_simp [hb_pos.ne']
        rw [hnorm_k, div_lt_iff₀ hb_pos]
        nlinarith

end ControlAffineCLF

/-! ### Part 2: Bohl–Brouwer covering theorem and Brockett's necessary condition -/

section BrockettObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bohl–Brouwer inward-field covering theorem** (proved directly from `brouwer_fixedPoint`
and Hilbert metric projection — no topological degree theory required).
If `K` is a compact convex set containing `0` in its interior, `F : E → E` is continuous on `K`,
and `⟪n, F x⟫ ≤ -m * ‖n‖` (`m > 0`) for every `x ∈ frontier K` and nonzero outward normal `n`
to `K` at `x`, then `Metric.ball 0 m ⊆ F '' K`. -/
@[main_result, folklore]
theorem brouwer_range_contains_ball_of_inward
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (h0 : (0 : E) ∈ interior K)
    {F : E → E} (hF : ContinuousOn F K) {m : ℝ} (_hm : 0 < m)
    (hinward : ∀ x ∈ frontier K, ∀ n : E, (∀ z ∈ K, ⟪n, z - x⟫_ℝ ≤ 0) → n ≠ 0 →
      ⟪n, F x⟫_ℝ ≤ -m * ‖n‖) :
    Metric.ball (0 : E) m ⊆ F '' K := by
  have hK_ne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hK_closed : IsClosed K := hK_comp.isClosed
  -- Existence of the metric projection `P : E → E` onto `K`
  have hex_proj : ∀ u : E, ∃ p ∈ K, ∀ z ∈ K, ⟪u - p, z - p⟫_ℝ ≤ 0 := fun u ↦ by
    obtain ⟨p, hpK, hpmin⟩ :=
      exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv u
    refine ⟨p, hpK, fun z hz ↦ ?_⟩
    exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv hpK).mp hpmin z hz
  let P : E → E := fun u ↦ (hex_proj u).choose
  have hP_mem : ∀ u, P u ∈ K := fun u ↦ (hex_proj u).choose_spec.1
  have hP_vi : ∀ u, ∀ z ∈ K, ⟪u - P u, z - P u⟫_ℝ ≤ 0 := fun u ↦ (hex_proj u).choose_spec.2
  have hP_lip : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun u v ↦ by
    have h1 := hP_vi u (P v) (hP_mem v)
    have h2 := hP_vi v (P u) (hP_mem u)
    have hsq : ‖P u - P v‖ ^ 2 ≤ ⟪u - v, P u - P v⟫_ℝ := by
      have hid : ⟪(u - P u) - (v - P v), P v - P u⟫_ℝ =
          ‖P u - P v‖ ^ 2 - ⟪u - v, P u - P v⟫_ℝ := by
        have : (u - P u) - (v - P v) = (u - v) - (P u - P v) := by abel
        rw [this, show P v - P u = -(P u - P v) by abel, inner_neg_right, inner_sub_left,
          real_inner_self_eq_norm_sq]
        ring
      have hneg : ⟪(u - P u) - (v - P v), P v - P u⟫_ℝ ≤ 0 := by
        rw [inner_sub_left]
        have h2' : ⟪v - P v, -(P v - P u)⟫_ℝ ≤ 0 := by
          simpa [show -(P v - P u) = P u - P v by abel] using h2
        rw [inner_neg_right] at h2'
        linarith
      linarith
    have hcs := real_inner_le_norm (u - v) (P u - P v)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    nlinarith [norm_nonneg (P u - P v), norm_nonneg (u - v)]
  -- Given `y ∈ ball 0 m`, apply Brouwer to `T(x) = P (x + (F x - y))`
  intro y hy
  have hy_lt : ‖y‖ < m := by simpa [Metric.mem_ball, dist_zero_right] using hy
  let T : E → E := fun x ↦ P (x + (F x - y))
  have hT_cont : ContinuousOn T K :=
    hP_lip.continuous.comp_continuousOn (continuousOn_id.add (hF.sub continuousOn_const))
  obtain ⟨xStar, hxK, hxfix⟩ := brouwer_fixedPoint hK_conv hK_comp hK_ne
    (fun x _ ↦ hP_mem _) hT_cont
  have hvi : ∀ z ∈ K, ⟪F xStar - y, z - xStar⟫_ℝ ≤ 0 := fun z hz ↦ by
    have h := hP_vi (xStar + (F xStar - y)) z hz
    have hTx : P (xStar + (F xStar - y)) = xStar := hxfix
    rw [hTx] at h
    simpa only [add_sub_cancel_left] using h
  refine ⟨xStar, hxK, ?_⟩
  by_contra hne
  have hn_ne : F xStar - y ≠ 0 := sub_ne_zero.mpr hne
  by_cases hint : xStar ∈ interior K
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior xStar hint
    let δ : ℝ := r / (2 * ‖F xStar - y‖)
    have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
    have hz_ball : xStar + δ • (F xStar - y) ∈ Metric.ball xStar r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      dsimp [δ]
      have hn_pos : 0 < ‖F xStar - y‖ := norm_pos_iff.mpr hn_ne
      field_simp [hn_pos.ne']
      linarith
    have hz_K : xStar + δ • (F xStar - y) ∈ K := interior_subset (hr_sub hz_ball)
    have h := hvi _ hz_K
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hn_pos : 0 < ‖F xStar - y‖ := norm_pos_iff.mpr hn_ne
    have hpos : 0 < δ * ‖F xStar - y‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hn_pos)
    linarith
  · have hfr : xStar ∈ frontier K := ⟨subset_closure hxK, hint⟩
    have hin := hinward xStar hfr (F xStar - y) hvi hn_ne
    have hcs : -⟪F xStar - y, y⟫_ℝ ≤ ‖F xStar - y‖ * ‖y‖ := by
      calc -⟪F xStar - y, y⟫_ℝ = ⟪F xStar - y, -y⟫_ℝ := (inner_neg_right _ _).symm
        _ ≤ ‖F xStar - y‖ * ‖-y‖ := real_inner_le_norm _ _
        _ = ‖F xStar - y‖ * ‖y‖ := by rw [norm_neg]
    have hnorm_sq : ‖F xStar - y‖ ^ 2 = ⟪F xStar - y, F xStar⟫_ℝ - ⟪F xStar - y, y⟫_ℝ := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    have hn_pos : 0 < ‖F xStar - y‖ := norm_pos_iff.mpr hn_ne
    have hlt : ‖F xStar - y‖ * ‖y‖ < m * ‖F xStar - y‖ := by
      rw [mul_comm m]; exact mul_lt_mul_of_pos_left hy_lt hn_pos
    have hsq_pos : 0 < ‖F xStar - y‖ ^ 2 := sq_pos_of_pos hn_pos
    linarith

/-- **Brockett's necessary topological condition (Condition iii)** for any continuous feedback
stabilizer `u = k(x)` (`k(0) = 0`) admitting a convex `C¹` strict Lyapunov function `V`
(in particular, any quadratic Lyapunov function `V(x) = ⟪x, P x⟫` with `P ≻ 0`).
*(Milestone 2 upgrade: remove convexity of `V` via Brouwer degree.)* -/
@[main_result, folklore, nolint unusedArguments]
theorem brockett_condition_three_of_convex_lyapunov
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → U → E) (hf : Continuous (Function.uncurry f))
    {k : E → U} (hk : Continuous k) (hk0 : k 0 = 0)
    {V : E → ℝ} {gradV : E → E}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_d : ∀ x, HasGradientAt V (gradV x) x)
    (hgrad_cont : Continuous gradV)
    (hV0 : V 0 = 0) (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    (hdec : ∀ x, x ≠ 0 → ⟪gradV x, f x (k x)⟫_ℝ < 0) :
    ∀ ε > 0, (0 : E) ∈ interior ((Function.uncurry f) '' (Metric.ball 0 ε ×ˢ Metric.ball 0 ε)) := by
  intro ε hε
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_d x).continuousAt
  -- Pick `r ∈ (0, ε)` so `‖k x‖ < ε` on `closedBall 0 r`
  obtain ⟨δk, hδk_pos, hδk⟩ := Metric.continuousAt_iff.mp hk.continuousAt ε hε
  set r : ℝ := min (ε / 2) (δk / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδk_pos)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hkr : ∀ x ∈ Metric.closedBall (0 : E) r, ‖k x‖ < ε := fun x hx ↦ by
    have hlt : dist x 0 < δk :=
      (Metric.mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδk_pos))
    simpa [hk0, dist_zero_right] using hδk hlt
  -- Handle trivial space cleanly
  by_cases hnt : Subsingleton E
  · have huniv :
        (Function.uncurry f) '' (Metric.ball (0 : E) ε ×ˢ Metric.ball (0 : U) ε) = Set.univ := by
      ext z; simp only [mem_univ, iff_true]
      exact ⟨(0, 0), ⟨mem_ball_self hε, mem_ball_self hε⟩, Subsingleton.elim _ _⟩
    rw [huniv, interior_univ]; exact mem_univ 0
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hnt
  -- Sublevel set `K = {x ∈ closedBall 0 r | V x ≤ c}` with `c = (inf_{sphere 0 r} V) / 2 > 0`
  have hsp_ne : (Metric.sphere (0 : E) r).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(r / ‖v‖) • v, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ r (norm_ne_zero_iff.mpr hv)
  have hsp_comp : IsCompact (Metric.sphere (0 : E) r) := isCompact_sphere 0 r
  obtain ⟨xs, hxs_sp, hxs_min⟩ := hsp_comp.exists_isMinOn hsp_ne hV_cont.continuousOn
  have hxs_ne : xs ≠ 0 := by
    intro h; rw [h, Metric.mem_sphere, dist_self] at hxs_sp; linarith
  set c : ℝ := V xs / 2
  have hc_pos : 0 < c := half_pos (hV_pos xs hxs_ne)
  let K : Set E := Metric.closedBall (0 : E) r ∩ {x | V x ≤ c}
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦
    ⟨convex_closedBall 0 r hx.1 hy.1 ha hb hab, by
      have h := hV_conv.2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at h
      have hxV : V x ≤ c := hx.2
      have hyV : V y ≤ c := hy.2
      change V (a • x + b • y) ≤ c
      nlinarith⟩
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_le hV_cont continuous_const)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset hK_closed Set.inter_subset_left
  have h0_int : (0 : E) ∈ interior K := by
    have hopen : IsOpen (Metric.ball (0 : E) r ∩ {x | V x < c}) :=
      Metric.isOpen_ball.inter (isOpen_lt hV_cont continuous_const)
    refine mem_interior.mpr ⟨_, fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, by
      change V x ≤ c; exact hx.2.le⟩,
      hopen, ⟨mem_ball_self hr_pos, by simp [hV0, hc_pos]⟩⟩
  have hK_sub_ball : K ⊆ Metric.ball (0 : E) r := fun x hx ↦ by
    rw [Metric.mem_ball]
    refine lt_of_le_of_ne (Metric.mem_closedBall.mp hx.1) fun heq ↦ ?_
    have hge : V xs ≤ V x := hxs_min (by rwa [Metric.mem_sphere])
    have hxV : V x ≤ V xs / 2 := hx.2
    linarith [hV_pos xs hxs_ne]
  have hfr_prop : ∀ x ∈ frontier K, x ∈ Metric.ball (0 : E) r ∧ V x = c ∧ x ≠ 0 := fun x hx ↦ by
    have hxK : x ∈ K := hK_closed.frontier_subset hx
    have hxb : x ∈ Metric.ball (0 : E) r := hK_sub_ball hxK
    have hVeq : V x = c := by
      by_contra hne
      have hlt : V x < c := lt_of_le_of_ne hxK.2 hne
      have hopen : IsOpen (Metric.ball (0 : E) r ∩ {z | V z < c}) :=
        Metric.isOpen_ball.inter (isOpen_lt hV_cont continuous_const)
      have hint : x ∈ interior K :=
        mem_interior.mpr ⟨_, fun z hz ↦ ⟨Metric.ball_subset_closedBall hz.1, by
          change V z ≤ c; exact hz.2.le⟩,
          hopen, ⟨hxb, hlt⟩⟩
      exact hx.2 hint
    have hxne : x ≠ 0 := by intro h; rw [h, hV0] at hVeq; linarith
    exact ⟨hxb, hVeq, hxne⟩
  have hfr_comp : IsCompact (frontier K) :=
    hK_comp.of_isClosed_subset isClosed_frontier hK_closed.frontier_subset
  have hfr_ne : (frontier K).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hopenK : IsOpen K := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      have hni : x ∉ frontier K := by simp [hemp]
      have hint : x ∈ interior K := by
        by_contra hni'
        exact hni ⟨subset_closure hx, hni'⟩
      exact mem_interior_iff_mem_nhds.mp hint
    have hclopen : IsClopen K := ⟨hK_closed, hopenK⟩
    have : K = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, interior_subset h0_int⟩)
    have hxs_in : xs ∈ K := this ▸ mem_univ xs
    have hxsV : V xs ≤ V xs / 2 := hxs_in.2
    linarith [hV_pos xs hxs_ne]
  let F : E → E := fun x ↦ f x (k x)
  have hF_cont : Continuous F := hf.comp (continuous_id.prodMk hk)
  -- Uniform strict decrease and gradient bound on compact `frontier K`
  obtain ⟨xm, hxm_fr, hxm_max⟩ :=
    hfr_comp.exists_isMaxOn hfr_ne
      (Continuous.inner hgrad_cont hF_cont : Continuous (fun t ↦ ⟪gradV t, F t⟫_ℝ)).continuousOn
  obtain ⟨xg, hxg_fr, hxg_max⟩ :=
    hfr_comp.exists_isMaxOn hfr_ne hgrad_cont.norm.continuousOn
  set μ : ℝ := -⟪gradV xm, F xm⟫_ℝ
  have hμ_pos : 0 < μ := neg_pos.mpr (hdec xm (hfr_prop xm hxm_fr).2.2)
  set G : ℝ := max ‖gradV xg‖ 1
  have hG_pos : 0 < G := lt_of_lt_of_le one_pos (le_max_right _ _)
  set m : ℝ := μ / (2 * G)
  have hm_pos : 0 < m := div_pos hμ_pos (by positivity)
  have hball : Metric.ball (0 : E) m ⊆ F '' K := by
    refine brouwer_range_contains_ball_of_inward hK_conv hK_comp h0_int
      hF_cont.continuousOn hm_pos ?_
    intro x hx n hn_cone hn_ne
    obtain ⟨hxb, hVeq, hxne⟩ := hfr_prop x hx
    have hμ_x : ⟪gradV x, F x⟫_ℝ ≤ -μ := by
      have hmax : ⟪gradV x, F x⟫_ℝ ≤ ⟪gradV xm, F xm⟫_ℝ := hxm_max hx
      linarith
    have hG_x : ‖gradV x‖ ≤ G := (hxg_max hx).trans (le_max_left _ _)
    let v : E := F x + (m / ‖n‖) • n
    have hgv_neg : ⟪gradV x, v⟫_ℝ < 0 := by
      have hcs : ⟪gradV x, (m / ‖n‖) • n⟫_ℝ ≤ ‖gradV x‖ * m := by
        rw [inner_smul_right]
        calc (m / ‖n‖) * ⟪gradV x, n⟫_ℝ
            ≤ (m / ‖n‖) * (‖gradV x‖ * ‖n‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
          _ = ‖gradV x‖ * m := by field_simp [(norm_pos_iff.mpr hn_ne).ne']
      have hGm : ‖gradV x‖ * m ≤ μ / 2 := by
        calc ‖gradV x‖ * m ≤ G * (μ / (2 * G)) := mul_le_mul_of_nonneg_right hG_x hm_pos.le
          _ = μ / 2 := by field_simp [hG_pos.ne']
      rw [inner_add_right]; linarith
    -- For sufficiently small `s > 0`, `x + s • v ∈ K`
    have hslope :
        Tendsto (fun s : ℝ ↦ s⁻¹ * (V (x + s • v) - V x)) (𝓝[>] 0) (𝓝 ⟪gradV x, v⟫_ℝ) := by
      have hd : HasDerivAt (fun s : ℝ ↦ V (x + s • v)) ⟪gradV x, v⟫_ℝ 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
            simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
          simpa using h1.const_add x
        have hcomp :=
          (show HasFDerivAt V ((InnerProductSpace.toDual ℝ E) (gradV x)) (x + (0 : ℝ) • v) by
            simpa using (hV_d x).hasFDerivAt).comp_hasDerivAt 0 hlin
        exact by
          change HasDerivAt (V ∘ fun s : ℝ ↦ x + s • v) ⟪gradV x, v⟫_ℝ 0
          simpa [InnerProductSpace.toDual_apply_apply] using hcomp
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 (fun _ hs ↦ ne_of_gt hs))
      exact hs.congr fun s ↦ by simp [smul_eq_mul]
    have hev_V : ∀ᶠ s : ℝ in 𝓝[>] 0, s⁻¹ * (V (x + s • v) - V x) < 0 :=
      hslope.eventually (gt_mem_nhds hgv_neg)
    have hball_open : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∈ Metric.ball (0 : E) r := by
      have hc : Continuous (fun s : ℝ ↦ x + s • v) := by fun_prop
      have ht : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht.eventually (Metric.isOpen_ball.mem_nhds hxb)
    have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs_pos, hs_b, hs_V⟩ := (hpos_ev.and (hball_open.and hev_V)).exists
    have hV_le : V (x + s • v) ≤ c := by
      have : V (x + s • v) - V x < 0 := by
        have := mul_neg_of_pos_of_neg hs_pos hs_V
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
        exact this
      linarith
    have hzx_K : x + s • v ∈ K := ⟨Metric.ball_subset_closedBall hs_b, hV_le⟩
    have hcone := hn_cone _ hzx_K
    rw [add_sub_cancel_left, inner_smul_right] at hcone
    have hnv_le : ⟪n, v⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right hcone hs_pos
    have hnv_exp : ⟪n, v⟫_ℝ = ⟪n, F x⟫_ℝ + m * ‖n‖ := by
      simp only [v, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr hn_ne).ne']
    linarith
  refine mem_interior.mpr ⟨Metric.ball 0 m, ?_, Metric.isOpen_ball, mem_ball_self hm_pos⟩
  intro y hy
  obtain ⟨x, hxK, rfl⟩ := hball hy
  refine ⟨(x, k x), ⟨?_, ?_⟩, rfl⟩
  · exact Metric.ball_subset_ball hr_lt_ε.le (hK_sub_ball hxK)
  · simpa [Metric.mem_ball, dist_zero_right] using hkr x hxK.1

/-- The classic 3D nonholonomic Brockett integrator:
`ẋ₁ = u₁`, `ẋ₂ = u₂`, `ẋ₃ = x₁ u₂ - x₂ u₁`. -/
def brockettIntegrator (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0, u 1, x 0 * u 1 - x 1 * u 0]

/-- The Brockett integrator misses every point `(0, 0, δ)` with `δ ≠ 0`, violating Brockett's
necessary range-surjectivity condition. -/
@[main_result, folklore]
theorem brockett_integrator_not_range_surjective_nhds :
    ∀ δ : ℝ, δ ≠ 0 →
      (WithLp.toLp 2 ![0, 0, δ]) ∉ Set.range (Function.uncurry brockettIntegrator) := by
  intro δ hδ ⟨⟨x, u⟩, h⟩
  have h0 : u 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simpa [brockettIntegrator] using this
  have h1 : u 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simpa [brockettIntegrator] using this
  have h2 : x 0 * u 1 - x 1 * u 0 = δ := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simpa [brockettIntegrator] using this
  rw [h0, h1] at h2
  simp at h2
  exact hδ h2.symm

/-- Corollary: the Brockett integrator admits **no** continuous feedback stabilizer with a convex
`C¹` strict Lyapunov function (in particular, no quadratic Lyapunov function). -/
theorem brockett_integrator_no_convex_lyapunov_stabilizer
    {k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hk : Continuous k) (hk0 : k 0 = 0)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {gradV : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV_conv : ConvexOn ℝ Set.univ V)
    (hV_d : ∀ x, HasGradientAt V (gradV x) x)
    (hgrad_cont : Continuous gradV)
    (hV0 : V 0 = 0) (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    (hdec : ∀ x, x ≠ 0 → ⟪gradV x, brockettIntegrator x (k x)⟫_ℝ < 0) :
    False := by
  have hcont : Continuous (Function.uncurry brockettIntegrator) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0)
      exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1)
      exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        p.1 0 * p.2 1 - p.1 1 * p.2 0)
      exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).sub
        (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
  have hint := brockett_condition_three_of_convex_lyapunov brockettIntegrator hcont hk hk0
    hV_conv hV_d hgrad_cont hV0 hV_pos hdec 1 one_pos
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hint
  set δ : ℝ := ρ / 2
  have hδ_pos : 0 < δ := half_pos hρ_pos
  have hmem : WithLp.toLp 2 ![0, 0, δ] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (![0, 0, δ] : Fin 3 → ℝ)‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hnorm : ‖WithLp.toLp 2 (![0, 0, δ] : Fin 3 → ℝ)‖ = δ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 0, δ] : Fin 3 → ℝ))]
    rw [hnorm]; dsimp [δ]; linarith
  obtain ⟨p, _, hp⟩ := interior_subset (hρ_sub hmem)
  exact brockett_integrator_not_range_surjective_nhds δ hδ_pos.ne' ⟨p, hp⟩

end BrockettObstruction

end OptimizationDynamics.Systems
