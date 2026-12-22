/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.Bellman

/-!
# Weighted Bellman operators, contraction, and fixed-point uniqueness (`14.15`–`14.18`)

This module extends the bounded measurable (`BM`) and Feller continuous (`CB`) Bellman theory of
`Bellman.lean`, `ActionValue.lean`, `ValueIteration.lean`, and `PolicyIteration.lean` to the
**unbounded `V`-weighted Banach spaces** of Puterman §6.10 (`[puterman1994]`):

1. **`StateWeight S` and Banach space `WeightedMeasurable w`**:
   For a measurable weight `w : S → ℝ` with `∀ s, 1 ≤ w s`, `WeightedMeasurable w` consists
   of measurable functions `f : S → ℝ` with `∃ C, ∀ s, |f s| ≤ C * w s`, equipped with the
   exact weighted supremum norm `‖f‖_w = sup_s |f s| / w s` transported isometrically from
   `BoundedMeasurable S` via `f ↦ f / w`.

2. **Unbounded `V`-weighted discounted MDP (`WeightedMDP S A`)**:
   On an arbitrary measurable state space `S` and Polish Borel action space `A`, with compact
   nonempty Effros-measurable admissible sets `Γ(s)`, jointly measurable cost satisfying
   `|c(s, a)| ≤ C w(s)`, transition drift `∫ w dP(s, a) ≤ α w(s)`, and `γ α < 1` (requiring
   neither `γ < 1` nor `α ≤ 1` separately). `WeightedMDP.ofGeneralMDP` embeds every
   `GeneralMDP S A` with constant weight `w ≡ 1` and `α = 1`.

3. **Core results covering `14.15`–`14.18` at full measurable/Polish generality**:
   * `14.15` (**Bellman expectation operator**): `weightedPolicyOperator` (`T^κ`) on
     `WeightedMeasurable w`, with monotonicity, Blackwell constant-shift, and exact contraction.
   * `14.16` (**Bellman optimality operator**): `weightedBellmanOperator` (`T`) via measurable
     Berge / KRN selection, with pointwise attainment, monotonicity, Blackwell constant-shift,
     and `T v ≤ T^κ v` for every admissible Markov kernel `κ`.
   * `14.17` (**Bellman contraction theorem**): `weightedPolicyOperator_contracting` and
     `weightedBellmanOperator_contracting` as `(γ α)`-contractions in `‖·‖_w`
     (`[puterman1994]`).
   * `14.18` (**Bellman fixed-point uniqueness**): `weightedPolicyValue_unique`,
     `weightedOptimalValue_unique`, `weightedOptimalQ_unique`,
     `exists_optimal_stationary_policy_weighted`, `optimal_policy_of_bellman_fixed_point_weighted`,
     and `optimal_policy_of_bellman_fixed_point_general`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OptimizationDynamics

/-- A measurable state weight function `w : S → ℝ` bounded below by `1` everywhere
(Puterman §6.10). Constant weight `w ≡ 1` recovers `BoundedMeasurable S` isometrically. -/
structure StateWeight (S : Type*) [MeasurableSpace S] where
  /-- Underlying weight function `w(s)`. -/
  toFun : S → ℝ
  /-- Measurability of the weight. -/
  measurable_toFun : Measurable toFun
  /-- Uniform lower bound `1 ≤ w(s)`. -/
  one_le : ∀ s, 1 ≤ toFun s

namespace StateWeight

variable {S : Type*} [MeasurableSpace S]

instance : FunLike (StateWeight S) S ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : S → ℝ) (hm : Measurable f) (h1 : ∀ s, 1 ≤ f s) :
    ((⟨f, hm, h1⟩ : StateWeight S) : S → ℝ) = f := rfl

theorem measurable (w : StateWeight S) : Measurable (w : S → ℝ) := w.measurable_toFun

theorem pos (w : StateWeight S) (s : S) : 0 < w s := lt_of_lt_of_le zero_lt_one (w.one_le s)

theorem nonneg (w : StateWeight S) (s : S) : 0 ≤ w s := (w.pos s).le

theorem ne_zero (w : StateWeight S) (s : S) : w s ≠ 0 := (w.pos s).ne'

/-- Constant unit weight `w(s) = 1`. -/
def one (S : Type*) [MeasurableSpace S] : StateWeight S where
  toFun _ := 1
  measurable_toFun := measurable_const
  one_le _ := le_rfl

@[simp] theorem one_apply (s : S) : StateWeight.one S s = 1 := rfl

end StateWeight

/-- The Puterman §6.10 Banach space of measurable functions `f : S → ℝ` with finite weighted
supremum norm `‖f‖_w = sup_s |f(s)| / w(s)`. -/
structure WeightedMeasurable {S : Type*} [MeasurableSpace S] (w : StateWeight S) where
  /-- Underlying real-valued function. -/
  toFun : S → ℝ
  /-- Measurability with respect to the state sigma-algebra. -/
  measurable_toFun : Measurable toFun
  /-- Weighted boundedness `|f(s)| ≤ C w(s)`. -/
  exists_bound : ∃ C : ℝ, ∀ s, |toFun s| ≤ C * w s

namespace WeightedMeasurable

variable {S : Type*} [MeasurableSpace S] {w : StateWeight S}

instance : FunLike (WeightedMeasurable w) S ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : S → ℝ) (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ s, |f s| ≤ C * w s) :
    ((⟨f, hm, hb⟩ : WeightedMeasurable w) : S → ℝ) = f := rfl

@[ext] theorem ext {f g : WeightedMeasurable w} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext f g h

theorem measurable (f : WeightedMeasurable w) : Measurable (f : S → ℝ) := f.measurable_toFun

theorem stronglyMeasurable (f : WeightedMeasurable w) : StronglyMeasurable (f : S → ℝ) :=
  f.measurable_toFun.stronglyMeasurable

theorem exists_nonneg_bound (f : WeightedMeasurable w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |f s| ≤ C * w s := by
  obtain ⟨C, hC⟩ := f.exists_bound
  refine ⟨max C 0, le_max_right _ _, fun s ↦ (hC s).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (w.nonneg s)

/-- Isometric normalization map `f ↦ f / w` into `BoundedMeasurable S`. -/
noncomputable def toBM (f : WeightedMeasurable w) : BoundedMeasurable S where
  toFun s := f s / w s
  measurable_toFun := f.measurable_toFun.div w.measurable
  exists_bound := by
    obtain ⟨C, hC⟩ := f.exists_bound
    refine ⟨C, fun s ↦ ?_⟩
    rw [abs_div, abs_of_pos (w.pos s), div_le_iff₀ (w.pos s)]
    exact hC s

@[simp] theorem toBM_apply (f : WeightedMeasurable w) (s : S) : f.toBM s = f s / w s := rfl

/-- Inverse isometric map `g ↦ g * w` from `BoundedMeasurable S`. -/
noncomputable def ofBM (g : BoundedMeasurable S) : WeightedMeasurable w where
  toFun s := g s * w s
  measurable_toFun := g.measurable.mul w.measurable
  exists_bound := by
    refine ⟨‖g‖, fun s ↦ ?_⟩
    rw [abs_mul, abs_of_pos (w.pos s)]
    exact mul_le_mul_of_nonneg_right (g.abs_apply_le_norm s) (w.nonneg s)

@[simp] theorem ofBM_apply (g : BoundedMeasurable S) (s : S) :
    (ofBM (w := w) g) s = g s * w s := rfl

@[simp] theorem toBM_ofBM (g : BoundedMeasurable S) : (ofBM (w := w) g).toBM = g := by
  ext s; simp [div_eq_iff (w.ne_zero s)]

@[simp] theorem ofBM_toBM (f : WeightedMeasurable w) : ofBM (w := w) f.toBM = f := by
  ext s; simp [div_mul_cancel₀ _ (w.ne_zero s)]

theorem toBM_injective : Function.Injective (toBM (w := w)) :=
  Function.LeftInverse.injective ofBM_toBM

/-- Constant function as a weighted measurable function (since `1 ≤ w s`). -/
def const (w : StateWeight S) (c : ℝ) : WeightedMeasurable w where
  toFun _ := c
  measurable_toFun := measurable_const
  exists_bound := ⟨|c|, fun s ↦ by
    calc |c| = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * w s := mul_le_mul_of_nonneg_left (w.one_le s) (abs_nonneg c)⟩

@[simp] theorem const_apply (c : ℝ) (s : S) : const w c s = c := rfl

/-- Embed `BoundedMeasurable S` into `WeightedMeasurable w` (contraction since `1 ≤ w s`). -/
def ofBoundedMeasurable (w : StateWeight S) (f : BoundedMeasurable S) : WeightedMeasurable w where
  toFun := f
  measurable_toFun := f.measurable
  exists_bound := ⟨‖f‖, fun s ↦ by
    have h1 : 1 ≤ w s := w.one_le s
    nlinarith [f.abs_apply_le_norm s, norm_nonneg f]⟩

@[simp] theorem ofBoundedMeasurable_apply (f : BoundedMeasurable S) (s : S) :
    ofBoundedMeasurable w f s = f s := rfl

instance : Zero (WeightedMeasurable w) := ⟨const w 0⟩

instance : Add (WeightedMeasurable w) where
  add f g :=
    { toFun := fun s ↦ f s + g s
      measurable_toFun := f.measurable.add g.measurable
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        refine ⟨Cf + Cg, fun s ↦ (abs_add_le _ _).trans ?_⟩
        rw [add_mul]
        exact add_le_add (hCf s) (hCg s) }

instance : Neg (WeightedMeasurable w) where
  neg f :=
    { toFun := fun s ↦ -f s
      measurable_toFun := f.measurable.neg
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        exact ⟨Cf, fun s ↦ by rw [abs_neg]; exact hCf s⟩ }

instance : Sub (WeightedMeasurable w) where
  sub f g :=
    { toFun := fun s ↦ f s - g s
      measurable_toFun := f.measurable.sub g.measurable
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        refine ⟨Cf + Cg, fun s ↦ (abs_sub _ _).trans ?_⟩
        rw [add_mul]
        exact add_le_add (hCf s) (hCg s) }

instance : SMul ℕ (WeightedMeasurable w) where
  smul n f :=
    { toFun := fun s ↦ (n : ℝ) * f s
      measurable_toFun := f.measurable.const_mul (n : ℝ)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨(n : ℝ) * Cf, fun s ↦ ?_⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCf s) (Nat.cast_nonneg n) }

instance : SMul ℤ (WeightedMeasurable w) where
  smul z f :=
    { toFun := fun s ↦ (z : ℝ) * f s
      measurable_toFun := f.measurable.const_mul (z : ℝ)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|(z : ℝ)| * Cf, fun s ↦ ?_⟩
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCf s) (abs_nonneg _) }

instance : SMul ℝ (WeightedMeasurable w) where
  smul r f :=
    { toFun := fun s ↦ r * f s
      measurable_toFun := f.measurable.const_mul r
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|r| * Cf, fun s ↦ ?_⟩
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCf s) (abs_nonneg r) }

@[simp] theorem zero_apply (s : S) : (0 : WeightedMeasurable w) s = 0 := rfl
@[simp] theorem add_apply (f g : WeightedMeasurable w) (s : S) : (f + g) s = f s + g s := rfl
@[simp] theorem neg_apply (f : WeightedMeasurable w) (s : S) : (-f) s = -f s := rfl
@[simp] theorem sub_apply (f g : WeightedMeasurable w) (s : S) : (f - g) s = f s - g s := rfl
@[simp] theorem smul_apply (r : ℝ) (f : WeightedMeasurable w) (s : S) :
    (r • f) s = r * f s := rfl

instance : AddCommGroup (WeightedMeasurable w) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by funext s; change (n : ℝ) * f s = n • f s; simp [nsmul_eq_mul])
    (fun f z ↦ by funext s; change (z : ℝ) * f s = z • f s; simp [zsmul_eq_mul])

instance : Module ℝ (WeightedMeasurable w) where
  one_smul f := ext fun s ↦ one_mul (f s)
  mul_smul r t f := ext fun s ↦ mul_assoc r t (f s)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r f g := ext fun s ↦ mul_add r (f s) (g s)
  add_smul r t f := ext fun s ↦ add_mul r t (f s)
  zero_smul f := ext fun s ↦ zero_mul (f s)

/-- Linear map implementing the isometric normalization `f ↦ f / w`. -/
noncomputable def toBMLinearMap (w : StateWeight S) :
    WeightedMeasurable w →ₗ[ℝ] BoundedMeasurable S where
  toFun := toBM
  map_add' f g := by ext s; simp [add_div]
  map_smul' r f := by ext s; simp [mul_div_assoc]

noncomputable instance : NormedAddCommGroup (WeightedMeasurable w) :=
  NormedAddCommGroup.induced (WeightedMeasurable w) (BoundedMeasurable S)
    (toBMLinearMap w).toAddMonoidHom toBM_injective

theorem norm_eq_toBM (f : WeightedMeasurable w) : ‖f‖ = ‖f.toBM‖ := rfl

theorem norm_le_iff {f : WeightedMeasurable w} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ s, |f s| ≤ C * w s := by
  rw [norm_eq_toBM, BoundedMeasurable.norm_le_iff hC]
  refine forall_congr' fun s ↦ ?_
  rw [toBM_apply, abs_div, abs_of_pos (w.pos s), div_le_iff₀ (w.pos s)]

theorem abs_apply_le_norm_mul_weight (f : WeightedMeasurable w) (s : S) :
    |f s| ≤ ‖f‖ * w s :=
  (norm_le_iff (norm_nonneg f)).mp le_rfl s

theorem dist_le_iff {f g : WeightedMeasurable w} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ s, |f s - g s| ≤ C * w s := by
  rw [dist_eq_norm]
  exact norm_le_iff hC

noncomputable instance : NormedSpace ℝ (WeightedMeasurable w) where
  norm_smul_le r f := by
    rw [norm_eq_toBM, norm_eq_toBM]
    have h : (r • f).toBM = r • f.toBM := (toBMLinearMap w).map_smul r f
    rw [h]
    exact norm_smul_le r f.toBM

/-- `WeightedMeasurable w` is a Banach space, inheriting completeness from
`BoundedMeasurable S` via the isometric linear bijection `f ↦ f / w`. -/
instance : CompleteSpace (WeightedMeasurable w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hbm : CauchySeq (fun n ↦ (u n).toBM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hbm
  refine ⟨ofBM (w := w) g, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : dist (u n) (ofBM (w := w) g) = dist (u n).toBM g := by
    change dist (u n).toBM (ofBM (w := w) g).toBM = dist (u n).toBM g
    rw [toBM_ofBM]
  rw [heq]
  exact hN n hn

/-- Pointwise partial order on `WeightedMeasurable w`. -/
instance : PartialOrder (WeightedMeasurable w) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

theorem le_def {f g : WeightedMeasurable w} : f ≤ g ↔ ∀ s, f s ≤ g s := Iff.rfl

/-- Every `f ∈ WeightedMeasurable w` is integrable whenever the weight `w` is integrable. -/
theorem integrable_of_weight_integrable (f : WeightedMeasurable w) {μ : Measure S}
    (hw : Integrable (w : S → ℝ) μ) : Integrable (f : S → ℝ) μ :=
  (hw.const_mul ‖f‖).mono' f.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ by
      simpa only [Real.norm_eq_abs] using f.abs_apply_le_norm_mul_weight s)

/-- Weighted expectation bound `|∫ f dμ| ≤ ‖f‖_w * ∫ w dμ`. -/
theorem abs_integral_le_norm_mul_integral_weight (f : WeightedMeasurable w) {μ : Measure S}
    (hw : Integrable (w : S → ℝ) μ) :
    |∫ s, f s ∂μ| ≤ ‖f‖ * ∫ s, w s ∂μ := by
  calc
    |∫ s, f s ∂μ| = ‖∫ s, f s ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖f s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖f‖ * w s ∂μ :=
      integral_mono (f.integrable_of_weight_integrable hw).norm (hw.const_mul ‖f‖)
        (fun s ↦ by simpa only [Real.norm_eq_abs] using f.abs_apply_le_norm_mul_weight s)
    _ = ‖f‖ * ∫ s, w s ∂μ := integral_const_mul _ _

/-- `ofBoundedMeasurable` is nonexpansive in the weighted norm. -/
theorem norm_ofBoundedMeasurable_le (f : BoundedMeasurable S) :
    ‖ofBoundedMeasurable w f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun s ↦ by
    rw [ofBoundedMeasurable_apply]
    have h1 : 1 ≤ w s := w.one_le s
    nlinarith [f.abs_apply_le_norm s, norm_nonneg f]

end WeightedMeasurable

/-! ### Unbounded `V`-weighted discounted MDPs (Puterman §6.10) -/

/-- A general discounted MDP with unbounded `w`-weighted costs and transition drift
`∫ w(s') dP(s, a)(s') ≤ α w(s)` satisfying `γ α < 1` (Puterman §6.10, `[puterman1994]`). -/
structure WeightedMDP (S A : Type*) [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] extends ControlledMarkovProcess S A where
  /-- State-dependent admissible action set `Γ(s)`. -/
  admissible : S → Set A
  /-- Every state has at least one admissible action. -/
  nonempty_admissible : ∀ s, (admissible s).Nonempty
  /-- Every admissible action fiber is compact. -/
  isCompact_admissible : ∀ s, IsCompact (admissible s)
  /-- The admissible action correspondence is Effros measurable. -/
  isEffrosMeasurable_admissible : Correspondence.IsEffrosMeasurable admissible
  /-- State weight function `w(s) ≥ 1`. -/
  weight : StateWeight S
  /-- One-step cost function `c(s, a)`. -/
  cost : S → A → ℝ
  /-- Joint measurability of the cost in `(s, a)`. -/
  measurable_cost : Measurable (Function.uncurry cost)
  /-- Weighted cost bound `|c(s, a)| ≤ C w(s)`. -/
  cost_bound : ∃ C : ℝ, ∀ s a, |cost s a| ≤ C * weight s
  /-- Integrability of the weight under every one-step transition distribution. -/
  integrable_weight : ∀ s a, Integrable (weight : S → ℝ) (transition (s, a))
  /-- One-step weight drift factor `α`. -/
  drift : NNReal
  /-- Drift inequality `∫ w(s') dP(s, a)(s') ≤ α w(s)`. -/
  integral_weight_le : ∀ s a, ∫ s', weight s' ∂transition (s, a) ≤ (drift : ℝ) * weight s
  /-- Discount factor `γ`. -/
  discount : NNReal
  /-- Puterman §6.10 weighted contraction condition `γ α < 1`. -/
  discount_mul_drift_lt_one : discount * drift < 1

namespace WeightedMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : WeightedMDP S A)

/-- Embed any bounded `GeneralMDP S A` into `WeightedMDP S A` with unit weight `w ≡ 1` and
drift factor `α = 1`. -/
def ofGeneralMDP (G : GeneralMDP S A) : WeightedMDP S A where
  toControlledMarkovProcess := G.toControlledMarkovProcess
  admissible := G.admissible
  nonempty_admissible := G.nonempty_admissible
  isCompact_admissible := G.isCompact_admissible
  isEffrosMeasurable_admissible := G.isEffrosMeasurable_admissible
  weight := StateWeight.one S
  cost := G.cost
  measurable_cost := G.measurable_cost
  cost_bound := by
    obtain ⟨C, hC⟩ := G.bounded_cost
    exact ⟨C, fun s a ↦ by simpa only [StateWeight.one_apply, mul_one] using hC s a⟩
  integrable_weight _ _ := integrable_const (1 : ℝ)
  drift := 1
  integral_weight_le _ _ := by simp [StateWeight.one_apply]
  discount := G.discount
  discount_mul_drift_lt_one := by simpa only [mul_one] using G.discount_lt_one

/-- Nonnegative weighted cost bound constant extracted from `M.cost_bound`. -/
noncomputable def costBound : ℝ := max M.cost_bound.choose 0

theorem costBound_nonneg : 0 ≤ M.costBound := le_max_right _ _

theorem abs_cost_le (s : S) (a : A) : |M.cost s a| ≤ M.costBound * M.weight s :=
  (M.cost_bound.choose_spec s a).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.weight.nonneg s))

theorem discount_nonneg : 0 ≤ (M.discount : ℝ) := M.discount.coe_nonneg

theorem drift_nonneg : 0 ≤ (M.drift : ℝ) := M.drift.coe_nonneg

theorem mul_drift_nonneg : 0 ≤ (M.discount : ℝ) * (M.drift : ℝ) :=
  mul_nonneg M.discount_nonneg M.drift_nonneg

theorem mul_drift_lt_one_real : (M.discount : ℝ) * (M.drift : ℝ) < 1 :=
  M.discount_mul_drift_lt_one

/-- Transition kernel induced by a stationary policy kernel `κ`. -/
noncomputable def policyTransition (κ : Kernel S A) : Kernel S S :=
  M.transition ∘ₖ (Kernel.id ×ₖ κ)

instance (κ : Kernel S A) [IsMarkovKernel κ] : IsMarkovKernel (M.policyTransition κ) := by
  dsimp only [policyTransition]; infer_instance

/-- Weighted one-step action value `Q_v(s, a) = c(s, a) + γ ∫ v(s') dP(s, a)(s')`. -/
noncomputable def actionValue (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.cost s a + (M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, a)

theorem abs_actionValue_le (v : WeightedMeasurable M.weight) (s : S) (a : A) :
    |M.actionValue v s a| ≤ (M.costBound + (M.discount : ℝ) * (M.drift : ℝ) * ‖v‖) *
      M.weight s := by
  have hint := v.abs_integral_le_norm_mul_integral_weight (M.integrable_weight s a)
  have hdrift := mul_le_mul_of_nonneg_left (M.integral_weight_le s a) (norm_nonneg v)
  calc
    |M.actionValue v s a|
        ≤ |M.cost s a| + (M.discount : ℝ) * |∫ s', v s' ∂M.transition (s, a)| := by
          dsimp only [actionValue]
          have := abs_add_le (M.cost s a) ((M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, a))
          rwa [abs_mul, abs_of_nonneg M.discount_nonneg] at this
    _ ≤ M.costBound * M.weight s +
          (M.discount : ℝ) * (‖v‖ * ((M.drift : ℝ) * M.weight s)) :=
      add_le_add (M.abs_cost_le s a)
        (mul_le_mul_of_nonneg_left (hint.trans hdrift) M.discount_nonneg)
    _ = (M.costBound + (M.discount : ℝ) * (M.drift : ℝ) * ‖v‖) * M.weight s := by ring

theorem abs_actionValue_sub_le (u v : WeightedMeasurable M.weight) (s : S) (a : A) :
    |M.actionValue u s a - M.actionValue v s a| ≤
      (M.discount : ℝ) * (M.drift : ℝ) * ‖u - v‖ * M.weight s := by
  have hdiff : M.actionValue u s a - M.actionValue v s a =
      (M.discount : ℝ) * ∫ s', (u - v) s' ∂M.transition (s, a) := by
    dsimp only [actionValue]
    rw [show (fun s' ↦ (u - v) s') = fun s' ↦ u s' - v s' from rfl,
      integral_sub (u.integrable_of_weight_integrable (M.integrable_weight s a))
        (v.integrable_of_weight_integrable (M.integrable_weight s a))]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  calc
    (M.discount : ℝ) * |∫ s', (u - v) s' ∂M.transition (s, a)|
        ≤ (M.discount : ℝ) * (‖u - v‖ * ∫ s', M.weight s' ∂M.transition (s, a)) :=
      mul_le_mul_of_nonneg_left
        ((u - v).abs_integral_le_norm_mul_integral_weight (M.integrable_weight s a))
        M.discount_nonneg
    _ ≤ (M.discount : ℝ) * (‖u - v‖ * ((M.drift : ℝ) * M.weight s)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (M.integral_weight_le s a) (norm_nonneg _))
        M.discount_nonneg
    _ = (M.discount : ℝ) * (M.drift : ℝ) * ‖u - v‖ * M.weight s := by ring

theorem actionValue_measurable_uncurry (v : WeightedMeasurable M.weight) :
    Measurable (Function.uncurry (M.actionValue v)) := by
  have hint : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  exact M.measurable_cost.add (hint.const_mul _)

theorem actionValue_measurable_left (v : WeightedMeasurable M.weight) (a : A) :
    Measurable (fun s ↦ M.actionValue v s a) :=
  (M.actionValue_measurable_uncurry v).comp (measurable_id.prodMk measurable_const)

theorem actionValue_integrable_kernel (κ : Kernel S A) [IsMarkovKernel κ]
    (v : WeightedMeasurable M.weight) (s : S) :
    Integrable (fun a ↦ M.actionValue v s a) (κ s) :=
  Integrable.of_bound
    ((M.actionValue_measurable_uncurry v).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ((M.costBound + (M.discount : ℝ) * (M.drift : ℝ) * ‖v‖) * M.weight s)
    (Eventually.of_forall fun a ↦ by
      simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v s a)

/-! ### `14.15`: Weighted Bellman expectation operator `T^κ` -/

/-- **Weighted Bellman expectation operator (`14.15`)** on `WeightedMeasurable M.weight`
for any Markov policy kernel `κ : Kernel S A` [puterman1994]. -/
noncomputable def weightedPolicyOperator (κ : Kernel S A) [IsMarkovKernel κ]
    (v : WeightedMeasurable M.weight) : WeightedMeasurable M.weight where
  toFun s := ∫ a, M.actionValue v s a ∂κ s
  measurable_toFun := by
    have hcomp : Measurable (fun p : (S × S) × A ↦ M.actionValue v p.1.1 p.2) :=
      (M.actionValue_measurable_uncurry v).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hcomp.stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst)).measurable.comp
        ((measurable_id (α := S)).prodMk (measurable_id (α := S)))
  exists_bound := by
    set B := M.costBound + (M.discount : ℝ) * (M.drift : ℝ) * ‖v‖
    refine ⟨B, fun s ↦ ?_⟩
    calc
      |∫ a, M.actionValue v s a ∂κ s|
          = ‖∫ a, M.actionValue v s a ∂κ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖M.actionValue v s a‖ ∂κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, B * M.weight s ∂κ s :=
        integral_mono (M.actionValue_integrable_kernel κ v s).norm (integrable_const _)
          (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v s a)
      _ = B * M.weight s := by simp

@[simp] theorem weightedPolicyOperator_apply (κ : Kernel S A) [IsMarkovKernel κ]
    (v : WeightedMeasurable M.weight) (s : S) :
    M.weightedPolicyOperator κ v s = ∫ a, M.actionValue v s a ∂κ s := rfl

theorem weightedPolicyOperator_deterministic {f : S → A} (hf : Measurable f)
    (v : WeightedMeasurable M.weight) (s : S) :
    M.weightedPolicyOperator (Kernel.deterministic f hf) v s = M.actionValue v s (f s) := by
  rw [weightedPolicyOperator_apply, Kernel.deterministic_apply]
  have hm : Measurable (fun a ↦ M.actionValue v s a) :=
    (M.actionValue_measurable_uncurry v).comp (measurable_const.prodMk measurable_id)
  exact integral_dirac' _ (f s) hm.stronglyMeasurable

theorem weightedPolicyOperator_mono (κ : Kernel S A) [IsMarkovKernel κ]
    {u v : WeightedMeasurable M.weight} (huv : u ≤ v) :
    M.weightedPolicyOperator κ u ≤ M.weightedPolicyOperator κ v := by
  intro s
  apply integral_mono (M.actionValue_integrable_kernel κ u s)
    (M.actionValue_integrable_kernel κ v s)
  intro a
  dsimp only [actionValue]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_mono (u.integrable_of_weight_integrable (M.integrable_weight s a))
      (v.integrable_of_weight_integrable (M.integrable_weight s a)) huv)
    M.discount_nonneg) _

/-- Blackwell constant-shift identity for `T^κ`: `T^κ (u + r • 1) = T^κ u + γ r • 1`. -/
theorem weightedPolicyOperator_add_const (κ : Kernel S A) [IsMarkovKernel κ]
    (u : WeightedMeasurable M.weight) (r : ℝ) :
    M.weightedPolicyOperator κ (u + WeightedMeasurable.const M.weight r) =
      M.weightedPolicyOperator κ u +
        WeightedMeasurable.const M.weight ((M.discount : ℝ) * r) := by
  ext s
  have heq (a : A) :
      M.actionValue (⇑(u + WeightedMeasurable.const M.weight r)) s a =
        M.actionValue (⇑u) s a + (M.discount : ℝ) * r := by
    dsimp only [actionValue]
    have hsub : (fun s' ↦ (u + WeightedMeasurable.const M.weight r) s') =
        fun s' ↦ u s' + r := rfl
    rw [hsub, integral_add (u.integrable_of_weight_integrable (M.integrable_weight s a))
      (integrable_const _), integral_const]
    simp; ring
  rw [weightedPolicyOperator_apply, WeightedMeasurable.add_apply, weightedPolicyOperator_apply,
    WeightedMeasurable.const_apply, integral_congr_ae (Eventually.of_forall heq),
    integral_add (M.actionValue_integrable_kernel κ u s) (integrable_const _), integral_const]
  simp

/-- **Weighted Bellman expectation contraction (`14.17`)** on `WeightedMeasurable M.weight`
with exact Lipschitz factor `γ α < 1` [puterman1994]. This differs from [puterman1994] by
working over an arbitrary measurable state space and Polish Borel action space with
state-dependent admissible sets. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := generalizes)]
theorem weightedPolicyOperator_contracting (κ : Kernel S A) [IsMarkovKernel κ] :
    ContractingWith (M.discount * M.drift) (M.weightedPolicyOperator κ) := by
  refine ⟨M.discount_mul_drift_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [NNReal.coe_mul, WeightedMeasurable.dist_le_iff (mul_nonneg M.mul_drift_nonneg dist_nonneg)]
  intro s
  have hsub : M.weightedPolicyOperator κ u s - M.weightedPolicyOperator κ v s =
      ∫ a, (M.actionValue u s a - M.actionValue v s a) ∂κ s :=
    (integral_sub (M.actionValue_integrable_kernel κ u s)
      (M.actionValue_integrable_kernel κ v s)).symm
  rw [hsub]
  calc
    |∫ a, (M.actionValue u s a - M.actionValue v s a) ∂κ s|
        = ‖∫ a, (M.actionValue u s a - M.actionValue v s a) ∂κ s‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖M.actionValue u s a - M.actionValue v s a‖ ∂κ s :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _a, (M.discount : ℝ) * (M.drift : ℝ) * ‖u - v‖ * M.weight s ∂κ s :=
      integral_mono
        ((M.actionValue_integrable_kernel κ u s).sub (M.actionValue_integrable_kernel κ v s)).norm
        (integrable_const _)
        (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_actionValue_sub_le u v s a)
    _ = (M.discount : ℝ) * (M.drift : ℝ) * dist u v * M.weight s := by
      rw [dist_eq_norm]; simp

/-- **Unique weighted policy value function (`14.18`)**: the unique fixed point of `T^κ` in
`WeightedMeasurable M.weight` [puterman1994]. -/
noncomputable def weightedPolicyValue (κ : Kernel S A) [IsMarkovKernel κ] :
    WeightedMeasurable M.weight :=
  (M.weightedPolicyOperator_contracting κ).fixedPoint (M.weightedPolicyOperator κ)

theorem weightedPolicyValue_fixed (κ : Kernel S A) [IsMarkovKernel κ] :
    M.weightedPolicyOperator κ (M.weightedPolicyValue κ) = M.weightedPolicyValue κ :=
  (M.weightedPolicyOperator_contracting κ).fixedPoint_isFixedPt

/-- Uniqueness of the weighted Bellman policy-evaluation fixed point (`14.18`) [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := generalizes)]
theorem weightedPolicyValue_unique (κ : Kernel S A) [IsMarkovKernel κ]
    {u : WeightedMeasurable M.weight}
    (hu : M.weightedPolicyOperator κ u = u) :
    u = M.weightedPolicyValue κ :=
  (M.weightedPolicyOperator_contracting κ).fixedPoint_unique hu

theorem weightedPolicyValue_le_of_le (κ : Kernel S A) [IsMarkovKernel κ]
    {u : WeightedMeasurable M.weight}
    (hu : M.weightedPolicyOperator κ u ≤ u) :
    M.weightedPolicyValue κ ≤ u := by
  have hind : ∀ n : ℕ, (M.weightedPolicyOperator κ)^[n] u ≤ u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (M.weightedPolicyOperator_mono κ ih).trans hu
  have htend : Tendsto (fun n ↦ (M.weightedPolicyOperator κ)^[n] u) atTop
      (𝓝 (M.weightedPolicyValue κ)) :=
    (M.weightedPolicyOperator_contracting κ).tendsto_iterate_fixedPoint u
  intro s
  have hpt : Tendsto (fun n ↦ (M.weightedPolicyOperator κ)^[n] u s) atTop
      (𝓝 (M.weightedPolicyValue κ s)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend (ε / M.weight s) (div_pos hε (M.weight.pos s))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := WeightedMeasurable.abs_apply_le_norm_mul_weight
      ((M.weightedPolicyOperator κ)^[n] u - M.weightedPolicyValue κ) s
    have h2 : ‖(M.weightedPolicyOperator κ)^[n] u - M.weightedPolicyValue κ‖ <
        ε / M.weight s := by
      simpa only [dist_eq_norm] using hN n hn
    have hlt := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 (M.weight.pos s))
    rwa [div_mul_cancel₀ _ (M.weight.ne_zero s)] at hlt
  exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ hind n s)

theorem le_weightedPolicyValue_of_le (κ : Kernel S A) [IsMarkovKernel κ]
    {u : WeightedMeasurable M.weight}
    (hu : u ≤ M.weightedPolicyOperator κ u) :
    u ≤ M.weightedPolicyValue κ := by
  have hind : ∀ n : ℕ, u ≤ (M.weightedPolicyOperator κ)^[n] u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hu.trans (M.weightedPolicyOperator_mono κ ih)
  have htend : Tendsto (fun n ↦ (M.weightedPolicyOperator κ)^[n] u) atTop
      (𝓝 (M.weightedPolicyValue κ)) :=
    (M.weightedPolicyOperator_contracting κ).tendsto_iterate_fixedPoint u
  intro s
  have hpt : Tendsto (fun n ↦ (M.weightedPolicyOperator κ)^[n] u s) atTop
      (𝓝 (M.weightedPolicyValue κ s)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend (ε / M.weight s) (div_pos hε (M.weight.pos s))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := WeightedMeasurable.abs_apply_le_norm_mul_weight
      ((M.weightedPolicyOperator κ)^[n] u - M.weightedPolicyValue κ) s
    have h2 : ‖(M.weightedPolicyOperator κ)^[n] u - M.weightedPolicyValue κ‖ <
        ε / M.weight s := by
      simpa only [dist_eq_norm] using hN n hn
    have hlt := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 (M.weight.pos s))
    rwa [div_mul_cancel₀ _ (M.weight.ne_zero s)] at hlt
  exact ge_of_tendsto hpt (Eventually.of_forall fun n ↦ hind n s)

/-! ### `14.16`–`14.18`: Weighted Bellman optimality operator, contraction, and uniqueness -/

/-- Weighted setwise continuity in the action variable: integrating every
`v ∈ WeightedMeasurable w` against `M.transition (s, a)` depends continuously on `a` for each
state `s`. -/
def SetwiseContinuousInAction : Prop :=
  ∀ (v : WeightedMeasurable M.weight) (s : S),
    Continuous (fun a ↦ ∫ s', v s' ∂M.transition (s, a))

/-- Pointwise weighted Bellman optimality value `inf_{a ∈ Γ(s)} Q_v(s, a)`. -/
noncomputable def bellmanFun (v : S → ℝ) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.actionValue v)) s

section Caratheodory

variable [BorelSpace A] [PolishSpace A]

omit [BorelSpace A] [PolishSpace A] in
theorem continuous_actionValue_right (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : WeightedMeasurable M.weight) (s : S) :
    Continuous (M.actionValue v s) :=
  (hcost_cont s).add ((hker v s).const_mul _)

/-- **Weighted Bellman optimality operator (`14.16`)** on `WeightedMeasurable M.weight`,
constructed via measurable Berge (`measurable_minimumValue`) with attained fiber minima
[puterman1994]. -/
noncomputable def weightedBellmanOperator (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : WeightedMeasurable M.weight) :
    WeightedMeasurable M.weight where
  toFun := M.bellmanFun v
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible (M.actionValue_measurable_left v)
      (M.continuous_actionValue_right hcost_cont hker v)
  exists_bound := by
    refine ⟨M.costBound + (M.discount : ℝ) * (M.drift : ℝ) * ‖v‖, fun s ↦ ?_⟩
    have hc : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s) :=
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · refine le_csInf ((M.nonempty_admissible s).image _) ?_
      rintro _ ⟨b, _, rfl⟩
      exact (abs_le.mp (M.abs_actionValue_le v s b)).1
    · obtain ⟨b, hb⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc).bddBelow
        ⟨b, hb, rfl⟩).trans (abs_le.mp (M.abs_actionValue_le v s b)).2

@[simp] theorem weightedBellmanOperator_apply (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : WeightedMeasurable M.weight) (s : S) :
    M.weightedBellmanOperator hcost_cont hker v s = M.bellmanFun v s := rfl

theorem weightedBellmanOperator_le_actionValue (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : WeightedMeasurable M.weight)
    (s : S) {a : A} (ha : a ∈ M.admissible s) :
    M.weightedBellmanOperator hcost_cont hker v s ≤ M.actionValue v s a :=
  csInf_le ((M.isCompact_admissible s).image_of_continuousOn
    (M.continuous_actionValue_right hcost_cont hker v s).continuousOn).bddBelow
    ⟨a, ha, rfl⟩

theorem weightedBellmanOperator_le_policyOperator (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (κ : Kernel S A) [IsMarkovKernel κ]
    (hκ : ∀ s, κ s (M.admissible s) = 1) (v : WeightedMeasurable M.weight) :
    M.weightedBellmanOperator hcost_cont hker v ≤ M.weightedPolicyOperator κ v := by
  intro s
  have hae : ∀ᵐ a ∂κ s, a ∈ M.admissible s := by
    rw [ae_iff]
    have hcomp : {a : A | a ∉ M.admissible s} = (M.admissible s)ᶜ := rfl
    rw [hcomp, measure_compl (M.isCompact_admissible s).isClosed.measurableSet
      (measure_ne_top _ _), hκ s, measure_univ, tsub_self]
  calc
    M.weightedBellmanOperator hcost_cont hker v s
        = ∫ _a, M.weightedBellmanOperator hcost_cont hker v s ∂κ s := by simp
    _ ≤ ∫ a, M.actionValue v s a ∂κ s :=
      integral_mono_ae (integrable_const _) (M.actionValue_integrable_kernel κ v s)
        (hae.mono fun a ha ↦ M.weightedBellmanOperator_le_actionValue hcost_cont hker v s ha)

theorem weightedBellmanOperator_mono (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {u v : WeightedMeasurable M.weight} (huv : u ≤ v) :
    M.weightedBellmanOperator hcost_cont hker u ≤
      M.weightedBellmanOperator hcost_cont hker v := by
  intro s
  have hcv : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s) :=
    (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
  obtain ⟨av, hav, hvalv⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcv
  have hmv : M.bellmanFun v s = M.actionValue v s av :=
    (show IsLeast ((fun a ↦ M.actionValue v s a) '' M.admissible s)
        (M.actionValue v s av) from
      ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalv hb⟩).csInf_eq
  rw [weightedBellmanOperator_apply, weightedBellmanOperator_apply, hmv]
  refine (csInf_le ((M.isCompact_admissible s).image_of_continuousOn
    (M.continuous_actionValue_right hcost_cont hker u s).continuousOn).bddBelow
    ⟨av, hav, rfl⟩).trans ?_
  dsimp only [actionValue]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_mono (u.integrable_of_weight_integrable (M.integrable_weight s av))
      (v.integrable_of_weight_integrable (M.integrable_weight s av)) huv)
    M.discount_nonneg) _

/-- Blackwell constant-shift identity for `T`: `T (u + r • 1) = T u + γ r • 1`. -/
theorem weightedBellmanOperator_add_const (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (u : WeightedMeasurable M.weight) (r : ℝ) :
    M.weightedBellmanOperator hcost_cont hker (u + WeightedMeasurable.const M.weight r) =
      M.weightedBellmanOperator hcost_cont hker u +
        WeightedMeasurable.const M.weight ((M.discount : ℝ) * r) := by
  ext s
  have heq (a : A) :
      M.actionValue (⇑(u + WeightedMeasurable.const M.weight r)) s a =
        M.actionValue (⇑u) s a + (M.discount : ℝ) * r := by
    dsimp only [actionValue]
    have hsub : (fun s' ↦ (u + WeightedMeasurable.const M.weight r) s') =
        fun s' ↦ u s' + r := rfl
    rw [hsub, integral_add (u.integrable_of_weight_integrable (M.integrable_weight s a))
      (integrable_const _), integral_const]
    simp; ring
  have hcv : ContinuousOn (fun a ↦ M.actionValue u s a) (M.admissible s) :=
    (M.continuous_actionValue_right hcost_cont hker u s).continuousOn
  obtain ⟨av, hav, hmin⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcv
  have hleast_u : IsLeast (M.actionValue u s '' M.admissible s) (M.actionValue u s av) :=
    ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin hb⟩
  have hleast_ur : IsLeast (M.actionValue (⇑(u + WeightedMeasurable.const M.weight r)) s ''
      M.admissible s) (M.actionValue u s av + (M.discount : ℝ) * r) := by
    refine ⟨⟨av, hav, heq av⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [heq b]
    exact add_le_add_left (hmin hb) _
  rw [weightedBellmanOperator_apply, WeightedMeasurable.add_apply, weightedBellmanOperator_apply,
    WeightedMeasurable.const_apply]
  change sInf (M.actionValue (⇑(u + WeightedMeasurable.const M.weight r)) s '' M.admissible s) =
    sInf (M.actionValue u s '' M.admissible s) + (M.discount : ℝ) * r
  rw [hleast_ur.csInf_eq, hleast_u.csInf_eq]

/-- **Weighted Bellman optimality contraction (`14.17`)** on the Banach space
`WeightedMeasurable M.weight` with strict contraction factor `γ α < 1` [puterman1994].
This differs from [puterman1994] by assuming continuity in the action rather than only
lower semicontinuity, and allowing general measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem weightedBellmanOperator_contracting (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    ContractingWith (M.discount * M.drift) (M.weightedBellmanOperator hcost_cont hker) := by
  refine ⟨M.discount_mul_drift_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [NNReal.coe_mul, WeightedMeasurable.dist_le_iff (mul_nonneg M.mul_drift_nonneg dist_nonneg)]
  intro s
  have hcu : ContinuousOn (fun a ↦ M.actionValue u s a) (M.admissible s) :=
    (M.continuous_actionValue_right hcost_cont hker u s).continuousOn
  have hcv : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s) :=
    (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
  obtain ⟨au, hau, hvalu⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcu
  obtain ⟨av, hav, hvalv⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcv
  have hmu : M.bellmanFun u s = M.actionValue u s au :=
    (show IsLeast ((fun a ↦ M.actionValue u s a) '' M.admissible s)
        (M.actionValue u s au) from
      ⟨⟨au, hau, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalu hb⟩).csInf_eq
  have hmv : M.bellmanFun v s = M.actionValue v s av :=
    (show IsLeast ((fun a ↦ M.actionValue v s a) '' M.admissible s)
        (M.actionValue v s av) from
      ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalv hb⟩).csInf_eq
  have hleu (a : A) (ha : a ∈ M.admissible s) : M.bellmanFun u s ≤ M.actionValue u s a :=
    M.weightedBellmanOperator_le_actionValue hcost_cont hker u s ha
  have hlev (a : A) (ha : a ∈ M.admissible s) : M.bellmanFun v s ≤ M.actionValue v s a :=
    M.weightedBellmanOperator_le_actionValue hcost_cont hker v s ha
  rw [weightedBellmanOperator_apply, weightedBellmanOperator_apply, dist_eq_norm,
    abs_sub_le_iff]
  constructor
  · have h := (abs_sub_le_iff.mp (M.abs_actionValue_sub_le u v s av)).1
    have hc : ((M.discount * M.drift : ℝ≥0) : ℝ) = (M.discount : ℝ) * (M.drift : ℝ) :=
      NNReal.coe_mul _ _
    linarith [hleu av hav, hmv, hc]
  · have h := (abs_sub_le_iff.mp (M.abs_actionValue_sub_le u v s au)).2
    have hc : ((M.discount * M.drift : ℝ≥0) : ℝ) = (M.discount : ℝ) * (M.drift : ℝ) :=
      NNReal.coe_mul _ _
    linarith [hlev au hau, hmu, hc]

/-- Unique weighted optimal value function `v* ∈ WeightedMeasurable M.weight` (`14.18`). -/
noncomputable def weightedOptimalValue (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) : WeightedMeasurable M.weight :=
  (M.weightedBellmanOperator_contracting hcost_cont hker).fixedPoint
    (M.weightedBellmanOperator hcost_cont hker)

theorem weightedOptimalValue_fixed (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.weightedBellmanOperator hcost_cont hker (M.weightedOptimalValue hcost_cont hker) =
      M.weightedOptimalValue hcost_cont hker :=
  (M.weightedBellmanOperator_contracting hcost_cont hker).fixedPoint_isFixedPt

/-- **Uniqueness of the weighted Bellman optimality fixed point (`14.18`)** [puterman1994].
This differs from [puterman1994] by assuming continuity in the action rather than only
lower semicontinuity, and working on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem weightedOptimalValue_unique (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {u : WeightedMeasurable M.weight}
    (hu : M.weightedBellmanOperator hcost_cont hker u = u) :
    u = M.weightedOptimalValue hcost_cont hker :=
  (M.weightedBellmanOperator_contracting hcost_cont hker).fixedPoint_unique hu

/-- **Uniqueness of the weighted Q-Bellman fixed point (`14.18`)**: any two `w`-weighted
Carathéodory action-value functions solving
`Q(s, a) = c(s, a) + γ ∫ inf_{a' ∈ Γ(s')} Q(s', a')` agree everywhere [puterman1994].
This differs from [puterman1994] by formulating uniqueness directly for Carathéodory
action-value functions on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem weightedOptimalQ_unique
    (Q₁ Q₂ : S → A → ℝ)
    (hm₁ : ∀ a, Measurable (fun s ↦ Q₁ s a))
    (hm₂ : ∀ a, Measurable (fun s ↦ Q₂ s a))
    (hc₁ : ∀ s, Continuous (Q₁ s))
    (hc₂ : ∀ s, Continuous (Q₂ s))
    (hb₁ : ∃ C : ℝ, ∀ s a, |Q₁ s a| ≤ C * M.weight s)
    (hb₂ : ∃ C : ℝ, ∀ s a, |Q₂ s a| ≤ C * M.weight s)
    (hfix₁ : ∀ s a, Q₁ s a = M.cost s a + (M.discount : ℝ) *
      ∫ s', ParametricOptimization.minimumValue M.admissible (Function.uncurry Q₁) s'
        ∂M.transition (s, a))
    (hfix₂ : ∀ s a, Q₂ s a = M.cost s a + (M.discount : ℝ) *
      ∫ s', ParametricOptimization.minimumValue M.admissible (Function.uncurry Q₂) s'
        ∂M.transition (s, a)) :
    ∀ s a, Q₁ s a = Q₂ s a := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  let mkV (Q : S → A → ℝ) (hm : ∀ a, Measurable (fun s ↦ Q s a))
      (hc : ∀ s, Continuous (Q s)) (hb : ∃ C : ℝ, ∀ s a, |Q s a| ≤ C * M.weight s) :
      WeightedMeasurable M.weight :=
    { toFun := ParametricOptimization.minimumValue M.admissible (Function.uncurry Q)
      measurable_toFun := ParametricOptimization.measurable_minimumValue M.isCompact_admissible
        M.nonempty_admissible M.isEffrosMeasurable_admissible hm hc
      exists_bound := by
        obtain ⟨C, hC⟩ := hb
        refine ⟨C, fun s ↦ ?_⟩
        rw [abs_le]
        refine ⟨le_csInf ((M.nonempty_admissible s).image _) ?_, ?_⟩
        · rintro _ ⟨b, _, rfl⟩; exact (abs_le.mp (hC s b)).1
        · obtain ⟨b, hb'⟩ := M.nonempty_admissible s
          exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn
            (hc s).continuousOn).bddBelow ⟨b, hb', rfl⟩).trans (abs_le.mp (hC s b)).2 }
  let v₁ := mkV Q₁ hm₁ hc₁ hb₁
  let v₂ := mkV Q₂ hm₂ hc₂ hb₂
  have hQdiff (s : S) (a : A) :
      |Q₁ s a - Q₂ s a| ≤
        (M.discount : ℝ) * (M.drift : ℝ) * ‖v₁ - v₂‖ * M.weight s := by
    have hv₁_eq (s' : S) : v₁ s' =
        ParametricOptimization.minimumValue M.admissible (Function.uncurry Q₁) s' := rfl
    have hv₂_eq (s' : S) : v₂ s' =
        ParametricOptimization.minimumValue M.admissible (Function.uncurry Q₂) s' := rfl
    have hdiff : Q₁ s a - Q₂ s a =
        (M.discount : ℝ) * ∫ s', (v₁ - v₂) s' ∂M.transition (s, a) := by
      rw [hfix₁ s a, hfix₂ s a]
      simp_rw [← hv₁_eq, ← hv₂_eq]
      have h1 : (fun s' ↦ (v₁ - v₂) s') = fun s' ↦ v₁ s' - v₂ s' := rfl
      rw [h1, integral_sub (v₁.integrable_of_weight_integrable (M.integrable_weight s a))
        (v₂.integrable_of_weight_integrable (M.integrable_weight s a))]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
    calc
      (M.discount : ℝ) * |∫ s', (v₁ - v₂) s' ∂M.transition (s, a)|
          ≤ (M.discount : ℝ) *
              (‖v₁ - v₂‖ * ∫ s', M.weight s' ∂M.transition (s, a)) :=
        mul_le_mul_of_nonneg_left
          ((v₁ - v₂).abs_integral_le_norm_mul_integral_weight (M.integrable_weight s a))
          M.discount_nonneg
      _ ≤ (M.discount : ℝ) * (‖v₁ - v₂‖ * ((M.drift : ℝ) * M.weight s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (M.integral_weight_le s a) (norm_nonneg _))
          M.discount_nonneg
      _ = (M.discount : ℝ) * (M.drift : ℝ) * ‖v₁ - v₂‖ * M.weight s := by ring
  have hV_le : ‖v₁ - v₂‖ ≤ (M.discount : ℝ) * (M.drift : ℝ) * ‖v₁ - v₂‖ := by
    rw [WeightedMeasurable.norm_le_iff (mul_nonneg M.mul_drift_nonneg (norm_nonneg _))]
    intro s
    obtain ⟨a₁, ha₁, hmin₁⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) (hc₁ s).continuousOn
    obtain ⟨a₂, ha₂, hmin₂⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) (hc₂ s).continuousOn
    have hm₁_eq : v₁ s = Q₁ s a₁ := by
      change sInf (Q₁ s '' M.admissible s) = Q₁ s a₁
      exact (show IsLeast (Q₁ s '' M.admissible s) (Q₁ s a₁) from
        ⟨⟨a₁, ha₁, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin₁ hb⟩).csInf_eq
    have hm₂_eq : v₂ s = Q₂ s a₂ := by
      change sInf (Q₂ s '' M.admissible s) = Q₂ s a₂
      exact (show IsLeast (Q₂ s '' M.admissible s) (Q₂ s a₂) from
        ⟨⟨a₂, ha₂, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin₂ hb⟩).csInf_eq
    have hle₁ : v₁ s ≤ Q₁ s a₂ := by
      change sInf (Q₁ s '' M.admissible s) ≤ Q₁ s a₂
      exact csInf_le
        ((M.isCompact_admissible s).image_of_continuousOn (hc₁ s).continuousOn).bddBelow
        ⟨a₂, ha₂, rfl⟩
    have hle₂ : v₂ s ≤ Q₂ s a₁ := by
      change sInf (Q₂ s '' M.admissible s) ≤ Q₂ s a₁
      exact csInf_le
        ((M.isCompact_admissible s).image_of_continuousOn (hc₂ s).continuousOn).bddBelow
        ⟨a₁, ha₁, rfl⟩
    rw [WeightedMeasurable.sub_apply, abs_sub_le_iff]
    exact ⟨by linarith [(abs_sub_le_iff.mp (hQdiff s a₂)).1],
           by linarith [(abs_sub_le_iff.mp (hQdiff s a₁)).2]⟩
  have hnorm0 : ‖v₁ - v₂‖ = 0 :=
    le_antisymm (by nlinarith [M.mul_drift_lt_one_real, norm_nonneg (v₁ - v₂)]) (norm_nonneg _)
  intro s a
  have h := hQdiff s a
  rw [hnorm0, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **Existence of an optimal measurable deterministic stationary policy (`14.18`)** in the
unbounded `V`-weighted MDP setting (`[puterman1994]` §6.10). This differs from [puterman1994]
by assuming continuity in the action rather than only lower semicontinuity. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem exists_optimal_stationary_policy_weighted (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue (M.weightedOptimalValue hcost_cont hker) s (f s) =
        M.weightedOptimalValue hcost_cont hker s) ∧
      M.weightedPolicyValue (Kernel.deterministic f hf) =
        M.weightedOptimalValue hcost_cont hker ∧
      (∀ (κ : Kernel S A) [IsMarkovKernel κ], (∀ s, κ s (M.admissible s) = 1) →
        M.weightedOptimalValue hcost_cont hker ≤ M.weightedPolicyValue κ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  set vstar := M.weightedOptimalValue hcost_cont hker
  have hfix : ∀ s, M.bellmanFun vstar s = vstar s := fun s ↦
    congrArg (fun g : WeightedMeasurable M.weight ↦ g s)
      (M.weightedOptimalValue_fixed hcost_cont hker)
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left vstar)
    (M.continuous_actionValue_right hcost_cont hker vstar)
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hbell_eq : ∀ s, M.actionValue vstar s (f s) = vstar s := fun s ↦
    (hmin s).2.trans (hfix s)
  have hTf : M.weightedPolicyOperator (Kernel.deterministic f hf) vstar = vstar := by
    ext s
    rw [M.weightedPolicyOperator_deterministic hf vstar s]
    exact hbell_eq s
  have hvf : M.weightedPolicyValue (Kernel.deterministic f hf) = vstar :=
    (M.weightedPolicyValue_unique (Kernel.deterministic f hf) hTf).symm
  refine ⟨f, hf, hmem, hbell_eq, hvf, ?_⟩
  intro κ _ hκ
  have hle : M.weightedPolicyOperator κ vstar ≥ vstar := by
    calc vstar = M.weightedBellmanOperator hcost_cont hker vstar :=
          (M.weightedOptimalValue_fixed hcost_cont hker).symm
      _ ≤ M.weightedPolicyOperator κ vstar :=
          M.weightedBellmanOperator_le_policyOperator hcost_cont hker κ hκ vstar
  exact M.le_weightedPolicyValue_of_le κ hle

/-- **Optimality from a Bellman fixed point (`14.18`)** in the unbounded `V`-weighted setting:
any `u ∈ WeightedMeasurable M.weight` solving `T u = u` equals `v*`, and any measurable admissible
selector achieving `Q_u(s, f s) = u s` achieves `v^f = v* ≤ v^κ` for all admissible kernels `κ`
[puterman1994]. This differs from [puterman1994] by assuming continuity in the action rather
than only lower semicontinuity. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem optimal_policy_of_bellman_fixed_point_weighted
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {u : WeightedMeasurable M.weight}
    (hu : M.weightedBellmanOperator hcost_cont hker u = u)
    {f : S → A} (hf : Measurable f) (hmem : ∀ s, f s ∈ M.admissible s)
    (hsel : ∀ s, M.actionValue u s (f s) = u s) :
    u = M.weightedOptimalValue hcost_cont hker ∧
    (∀ s, (Kernel.deterministic f hf) s (M.admissible s) = 1) ∧
    M.weightedPolicyValue (Kernel.deterministic f hf) = M.weightedOptimalValue hcost_cont hker ∧
    (∀ (κ : Kernel S A) [IsMarkovKernel κ], (∀ s, κ s (M.admissible s) = 1) →
      M.weightedPolicyValue (Kernel.deterministic f hf) ≤ M.weightedPolicyValue κ) := by
  have hu_eq := M.weightedOptimalValue_unique hcost_cont hker hu
  have hadm : ∀ s, (Kernel.deterministic f hf) s (M.admissible s) = 1 := fun s ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet,
      Set.indicator_of_mem (hmem s)]
    rfl
  have hTf : M.weightedPolicyOperator (Kernel.deterministic f hf) u = u := by
    ext s; rw [M.weightedPolicyOperator_deterministic hf u s]; exact hsel s
  have hvf : M.weightedPolicyValue (Kernel.deterministic f hf) = u :=
    (M.weightedPolicyValue_unique (Kernel.deterministic f hf) hTf).symm
  refine ⟨hu_eq, hadm, hvf.trans hu_eq, ?_⟩
  intro κ _ hκ
  rw [hvf]
  have hle : u ≤ M.weightedPolicyOperator κ u := by
    calc u = M.weightedBellmanOperator hcost_cont hker u := hu.symm
      _ ≤ M.weightedPolicyOperator κ u :=
        M.weightedBellmanOperator_le_policyOperator hcost_cont hker κ hκ u
  exact M.le_weightedPolicyValue_of_le κ hle

end Caratheodory

end WeightedMDP

namespace GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- **Optimality from a Bellman fixed point on `GeneralMDP S A` (`14.18`)**: any bounded
measurable fixed point `u` of `T` equals `v*`, and any measurable admissible selector achieving
`Q_u(s, f s) = u s` attains `v*` and beats **every** admissible full-history randomized policy `π`
for every initial probability measure `μ` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.6" (relation := generalizes)]
theorem optimal_policy_of_bellman_fixed_point_general [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {u : BoundedMeasurable S} (hu : M.bellmanOperatorBM hcost_cont hker u = u)
    {f : S → A} (hf : Measurable f) (hmem : ∀ s, f s ∈ M.admissible s)
    (hsel : ∀ s, M.actionValue u s (f s) = u s) :
    u = M.optimalValueBM hcost_cont hker ∧
    (∀ (μ : Measure S) [IsProbabilityMeasure μ],
      M.discountedReturn (deterministicPolicy f hf) μ =
        ∫ s, M.optimalValueBM hcost_cont hker s ∂μ) ∧
    (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
        (μ : Measure S) [IsProbabilityMeasure μ],
      M.IsAdmissiblePolicy π →
      M.discountedReturn (deterministicPolicy f hf) μ ≤ M.discountedReturn π μ) := by
  have hu_eq : u = M.optimalValueBM hcost_cont hker :=
    (M.bellmanOperatorBM_contracting hcost_cont hker).fixedPoint_unique hu
  have hret (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ = ∫ s, u s ∂μ :=
    M.discountedReturn_deterministicPolicy_eq_of_bellman_eq μ u hf hmem (fun s ↦ (hsel s).symm)
  refine ⟨hu_eq, fun μ _ ↦ by rw [hret μ, hu_eq], ?_⟩
  intro π _ _ μ _ hπ
  rw [hret μ]
  apply M.integral_le_discountedReturn_of_bellman_le π μ hπ u
  intro s a ha
  have hfix : M.bellmanFun u s = u s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) hu
  rw [← hfix]
  exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
    (M.continuous_actionValue_right hcost_cont hker u s).continuousOn).bddBelow
    ⟨a, ha, rfl⟩

end GeneralMDP

end OptimizationDynamics
