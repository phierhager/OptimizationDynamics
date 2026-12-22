/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Action-value functions and Q-Bellman contraction for general discounted MDPs

This module formalizes optimal and policy action-value (Q-) functions on `GeneralMDP S A` in both
regularity regimes:

1. **Carathéodory / setwise-continuous regime** on an arbitrary measurable state space `S` and
   Polish Borel action space `A`:
   * `BoundedCaratheodory S A`: the Banach space of uniformly bounded Carathéodory functions
     `Q : S → A → ℝ` (measurable in `s` for each `a`, continuous in `a` for each `s`) equipped
     with the supremum norm.
   * `GeneralMDP.qStateValueBM`: statewise infimum over `M.admissible s`, valued in
     `BoundedMeasurable S` via measurable Berge (`measurable_minimumValue`).
   * `GeneralMDP.qOperatorBM_contracting`: `discount`-contraction of the Q-Bellman operator on
     `BoundedCaratheodory S A` (`[puterman1994]`).
   * `GeneralMDP.optimalQBM`, `qStateValueBM_optimalQBM`, `optimalQBM_eq_actionValue`, and
     `policyQBM`.
   * Measurable greedy policy extraction (`exists_measurable_qGreedyBM`) and quantitative
     approximate-Q suboptimality bound `V^f(μ) - ∫ v* dμ ≤ 2 ‖Q - Q*‖ / (1 - γ)` against
     all
     admissible full-history policies.

2. **Weakly continuous / Feller regime** on a topological state space `S` with measurable open
   sets and Polish Borel action space `A`:
   * `GeneralMDP.qStateValueCB`, `qOperatorCB_contracting`, `optimalQCB`,
     `qStateValueCB_optimalQCB`, `optimalQCB_eq_actionValue`, and measurable greedy extraction with
     the same `2 ‖Q - Q*‖ / (1 - γ)` suboptimality bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace OptimizationDynamics

/-- Uniformly bounded Carathéodory functions `Q : S → A → ℝ` (measurable in `s` for each `a`,
continuous in `a` for each `s`). Equipped with the supremum norm via an isometric linear embedding
into `DiscreteCopy (S × A) →ᵇ ℝ`, this is a Banach space. -/
structure BoundedCaratheodory (S A : Type*) [MeasurableSpace S] [TopologicalSpace A] where
  /-- Underlying function. -/
  toFun : S → A → ℝ
  /-- Measurability in the state variable for each fixed action. -/
  measurable_left : ∀ a, Measurable (fun s ↦ toFun s a)
  /-- Continuity in the action variable for each fixed state. -/
  continuous_right : ∀ s, Continuous (toFun s)
  /-- Uniform bound across all state-action pairs. -/
  exists_bound : ∃ C : ℝ, ∀ s a, |toFun s a| ≤ C

namespace BoundedCaratheodory

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A]

instance : FunLike (BoundedCaratheodory S A) S (A → ℝ) where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext] theorem ext {f g : BoundedCaratheodory S A} (h : ∀ s a, f s a = g s a) : f = g :=
  DFunLike.ext f g fun s ↦ funext (h s)

theorem exists_nonneg_bound (f : BoundedCaratheodory S A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s a, |f s a| ≤ C := by
  obtain ⟨C, hC⟩ := f.exists_bound
  exact ⟨max C 0, le_max_right _ _, fun s a ↦ (hC s a).trans (le_max_left _ _)⟩

/-- Embed `BoundedCaratheodory S A` into `DiscreteCopy (S × A) →ᵇ ℝ`. -/
noncomputable def toDisc (f : BoundedCaratheodory S A) : DiscreteCopy (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun d ↦ f.toFun d.val.1 d.val.2, continuous_of_discreteTopology⟩
    (2 * Classical.choose f.exists_nonneg_bound)
    (fun d e ↦ by
      rw [Real.dist_eq]
      have hd := (Classical.choose_spec f.exists_nonneg_bound).2 d.val.1 d.val.2
      have he := (Classical.choose_spec f.exists_nonneg_bound).2 e.val.1 e.val.2
      exact (abs_sub _ _).trans (by
        change |f d.val.1 d.val.2| + |f e.val.1 e.val.2| ≤ _
        linarith))

@[simp] theorem toDisc_apply (f : BoundedCaratheodory S A) (s : S) (a : A) :
    f.toDisc ⟨(s, a)⟩ = f s a := rfl

theorem toDisc_injective : Function.Injective (toDisc (S := S) (A := A)) := by
  intro f g h
  ext s a
  exact congrArg (fun u : DiscreteCopy (S × A) →ᵇ ℝ ↦ u ⟨(s, a)⟩) h

instance : Zero (BoundedCaratheodory S A) :=
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ ↦ continuous_const,
    ⟨0, fun _ _ ↦ by simp⟩⟩⟩

instance : Add (BoundedCaratheodory S A) where
  add f g :=
    { toFun := fun s a ↦ f.toFun s a + g.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).add (g.measurable_left a)
      continuous_right := fun s ↦ (f.continuous_right s).add (g.continuous_right s)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        exact ⟨Cf + Cg, fun s a ↦ (abs_add_le _ _).trans (add_le_add (hCf s a) (hCg s a))⟩ }

instance : Neg (BoundedCaratheodory S A) where
  neg f :=
    { toFun := fun s a ↦ -f.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).neg
      continuous_right := fun s ↦ (f.continuous_right s).neg
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        exact ⟨Cf, fun s a ↦ by rw [abs_neg]; exact hCf s a⟩ }

instance : Sub (BoundedCaratheodory S A) where
  sub f g :=
    { toFun := fun s a ↦ f.toFun s a - g.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).sub (g.measurable_left a)
      continuous_right := fun s ↦ (f.continuous_right s).sub (g.continuous_right s)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        obtain ⟨Cg, hCg⟩ := g.exists_bound
        exact ⟨Cf + Cg, fun s a ↦ (abs_sub _ _).trans (add_le_add (hCf s a) (hCg s a))⟩ }

instance : SMul ℕ (BoundedCaratheodory S A) where
  smul n f :=
    { toFun := fun s a ↦ (n : ℝ) * f.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).const_mul (n : ℝ)
      continuous_right := fun s ↦ continuous_const.mul (f.continuous_right s)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨(n : ℝ) * Cf, fun s a ↦ ?_⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left (hCf s a) (Nat.cast_nonneg n) }

instance : SMul ℤ (BoundedCaratheodory S A) where
  smul z f :=
    { toFun := fun s a ↦ (z : ℝ) * f.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).const_mul (z : ℝ)
      continuous_right := fun s ↦ continuous_const.mul (f.continuous_right s)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|(z : ℝ)| * Cf, fun s a ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCf s a) (abs_nonneg _) }

instance : SMul ℝ (BoundedCaratheodory S A) where
  smul r f :=
    { toFun := fun s a ↦ r * f.toFun s a
      measurable_left := fun a ↦ (f.measurable_left a).const_mul r
      continuous_right := fun s ↦ continuous_const.mul (f.continuous_right s)
      exists_bound := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound
        refine ⟨|r| * Cf, fun s a ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCf s a) (abs_nonneg r) }

@[simp] theorem zero_apply (s : S) (a : A) : (0 : BoundedCaratheodory S A) s a = 0 := rfl
@[simp] theorem add_apply (f g : BoundedCaratheodory S A) (s : S) (a : A) :
    (f + g) s a = f s a + g s a := rfl
@[simp] theorem neg_apply (f : BoundedCaratheodory S A) (s : S) (a : A) :
    (-f) s a = -f s a := rfl
@[simp] theorem sub_apply (f g : BoundedCaratheodory S A) (s : S) (a : A) :
    (f - g) s a = f s a - g s a := rfl
@[simp] theorem smul_apply (r : ℝ) (f : BoundedCaratheodory S A) (s : S) (a : A) :
    (r • f) s a = r * f s a := rfl

instance : AddCommGroup (BoundedCaratheodory S A) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by
      funext s a; change (n : ℝ) * f.toFun s a = n • f.toFun s a; simp [nsmul_eq_mul])
    (fun f z ↦ by
      funext s a; change (z : ℝ) * f.toFun s a = z • f.toFun s a; simp [zsmul_eq_mul])

instance : Module ℝ (BoundedCaratheodory S A) where
  one_smul f := ext fun s a ↦ one_mul (f s a)
  mul_smul r t f := ext fun s a ↦ mul_assoc r t (f s a)
  smul_zero r := ext fun _ _ ↦ mul_zero r
  smul_add r f g := ext fun s a ↦ mul_add r (f s a) (g s a)
  add_smul r t f := ext fun s a ↦ add_mul r t (f s a)
  zero_smul f := ext fun s a ↦ zero_mul (f s a)

/-- Linear embedding of `BoundedCaratheodory S A` into `DiscreteCopy (S × A) →ᵇ ℝ`. -/
noncomputable def toDiscLinearMap (S A : Type*) [MeasurableSpace S] [TopologicalSpace A] :
    BoundedCaratheodory S A →ₗ[ℝ] (DiscreteCopy (S × A) →ᵇ ℝ) where
  toFun := toDisc
  map_add' _ _ := by ext ⟨⟨_, _⟩⟩; rfl
  map_smul' _ _ := by ext ⟨⟨_, _⟩⟩; rfl

noncomputable instance : NormedAddCommGroup (BoundedCaratheodory S A) :=
  NormedAddCommGroup.induced (BoundedCaratheodory S A) (DiscreteCopy (S × A) →ᵇ ℝ)
    (toDiscLinearMap S A).toAddMonoidHom toDisc_injective

theorem norm_eq_toDisc (f : BoundedCaratheodory S A) : ‖f‖ = ‖f.toDisc‖ := rfl

theorem norm_le_iff {f : BoundedCaratheodory S A} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ s a, |f s a| ≤ C := by
  rw [norm_eq_toDisc, BoundedContinuousFunction.norm_le hC]
  constructor
  · intro h s a
    simpa only [Real.norm_eq_abs, toDisc_apply] using h ⟨(s, a)⟩
  · intro h ⟨⟨s, a⟩⟩
    simpa only [Real.norm_eq_abs, toDisc_apply] using h s a

theorem abs_apply_le_norm (f : BoundedCaratheodory S A) (s : S) (a : A) : |f s a| ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mp le_rfl s a

theorem dist_le_iff {f g : BoundedCaratheodory S A} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ s a, |f s a - g s a| ≤ C := by
  rw [dist_eq_norm]
  exact norm_le_iff hC

noncomputable instance : NormedSpace ℝ (BoundedCaratheodory S A) where
  norm_smul_le r f := by
    rw [norm_eq_toDisc, norm_eq_toDisc]
    have h : (r • f).toDisc = r • f.toDisc := (toDiscLinearMap S A).map_smul r f
    rw [h]
    exact norm_smul_le r f.toDisc

/-- Uniform limits preserve measurability in `s`, continuity in `a`, and uniform boundedness, so
`BoundedCaratheodory S A` is a Banach space. -/
instance : CompleteSpace (BoundedCaratheodory S A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdisc : CauchySeq (fun n ↦ (u n).toDisc) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hdisc
  have hunif : TendstoUniformly (fun n (d : DiscreteCopy (S × A)) ↦ (u n).toDisc d) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
  have hmeas (a : A) : Measurable (fun s : S ↦ g ⟨(s, a)⟩) :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable_left a)
      (tendsto_pi_nhds.mpr fun s ↦ hunif.tendsto_at ⟨(s, a)⟩)
  have hcont (s : S) : Continuous (fun a : A ↦ g ⟨(s, a)⟩) := by
    have hs :
        TendstoUniformly (fun n (a : A) ↦ u n s a) (fun a : A ↦ g ⟨(s, a)⟩) atTop := by
      rw [Metric.tendstoUniformly_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif ε hε] with n hn a
      exact hn ⟨(s, a)⟩
    exact continuous_iff_continuousAt.mpr fun a ↦ by
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hs (ε / 3) (by linarith))
      have hev := (Metric.continuousAt_iff' (f := fun b : A ↦ u N s b) (b := a)).mp
        ((u N).continuous_right s).continuousAt (ε / 3) (by linarith)
      filter_upwards [hev] with b hb
      have h1 := hN N le_rfl a
      have h3 := hN N le_rfl b
      have htri1 := dist_triangle (g ⟨(s, b)⟩) (u N s b) (g ⟨(s, a)⟩)
      have htri2 := dist_triangle (u N s b) (u N s a) (g ⟨(s, a)⟩)
      rw [dist_comm] at h1
      linarith
  let f : BoundedCaratheodory S A :=
    ⟨fun s a ↦ g ⟨(s, a)⟩, hmeas, hcont,
      ⟨‖g‖, fun s a ↦ by
        simpa only [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm g ⟨(s, a)⟩⟩⟩
  have hfg : f.toDisc = g := by ext ⟨⟨s, a⟩⟩; rfl
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← hfg] at hN
  exact hN n hn

end BoundedCaratheodory

namespace GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Nonexpansiveness of the pointwise fiber minimum over compact nonempty admissible sets. -/
theorem abs_minimumValue_sub_le {f g : S → A → ℝ} {s : S} {R : ℝ}
    (hcf : ContinuousOn (f s) (M.admissible s)) (hcg : ContinuousOn (g s) (M.admissible s))
    (hbd : ∀ a ∈ M.admissible s, |f s a - g s a| ≤ R) :
    |ParametricOptimization.minimumValue M.admissible (Function.uncurry f) s -
      ParametricOptimization.minimumValue M.admissible (Function.uncurry g) s| ≤ R := by
  have hf_bdd : BddBelow (f s '' M.admissible s) :=
    ((M.isCompact_admissible s).image_of_continuousOn hcf).bddBelow
  have hg_bdd : BddBelow (g s '' M.admissible s) :=
    ((M.isCompact_admissible s).image_of_continuousOn hcg).bddBelow
  obtain ⟨af, haf, hvalf⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcf
  obtain ⟨ag, hag, hvalg⟩ :=
    (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcg
  have hmf : ParametricOptimization.minimumValue M.admissible (Function.uncurry f) s = f s af :=
    (show IsLeast (f s '' M.admissible s) (f s af) from
      ⟨⟨af, haf, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalf hb⟩).csInf_eq
  have hmg : ParametricOptimization.minimumValue M.admissible (Function.uncurry g) s = g s ag :=
    (show IsLeast (g s '' M.admissible s) (g s ag) from
      ⟨⟨ag, hag, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalg hb⟩).csInf_eq
  have hlef (a : A) (ha : a ∈ M.admissible s) :
      ParametricOptimization.minimumValue M.admissible (Function.uncurry f) s ≤ f s a :=
    csInf_le hf_bdd ⟨a, ha, rfl⟩
  have hleg (a : A) (ha : a ∈ M.admissible s) :
      ParametricOptimization.minimumValue M.admissible (Function.uncurry g) s ≤ g s a :=
    csInf_le hg_bdd ⟨a, ha, rfl⟩
  rw [abs_sub_le_iff]
  constructor
  · have h := (abs_sub_le_iff.mp (hbd ag hag)).1
    linarith [hlef ag hag, hmg]
  · have h := (abs_sub_le_iff.mp (hbd af haf)).2
    linarith [hleg af haf, hmf]

/-! ### Regime 1: Carathéodory / setwise-continuous Q-Bellman theory -/

section CaratheodoryQ

variable [BorelSpace A] [PolishSpace A]

/-- Embed the one-step action value of a bounded measurable continuation into
`BoundedCaratheodory S A`. -/
noncomputable def actionValueBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    BoundedCaratheodory S A where
  toFun := M.actionValue v
  measurable_left := M.actionValue_measurable_left v
  continuous_right := M.continuous_actionValue_right hcost_cont hker v
  exists_bound := ⟨M.costBound + M.discount * ‖v‖, M.abs_actionValue_le v⟩

omit [BorelSpace A] [PolishSpace A] in
@[simp] theorem actionValueBM_apply (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) (s : S) (a : A) :
    M.actionValueBM hcost_cont hker v s a = M.actionValue v s a := rfl

/-- Statewise infimum of a bounded Carathéodory Q-function over `M.admissible s`, returning a
bounded measurable state value via measurable Berge (`measurable_minimumValue`). -/
noncomputable def qStateValueBM (Q : BoundedCaratheodory S A) : BoundedMeasurable S where
  toFun := ParametricOptimization.minimumValue M.admissible (Function.uncurry Q)
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible Q.measurable_left Q.continuous_right
  exists_bound := by
    refine ⟨‖Q‖, fun s ↦ ?_⟩
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · refine le_csInf ((M.nonempty_admissible s).image _) ?_
      rintro _ ⟨a, _, rfl⟩
      exact (abs_le.mp (Q.abs_apply_le_norm s a)).1
    · obtain ⟨a, ha⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (Q.continuous_right s).continuousOn).bddBelow ⟨a, ha, rfl⟩).trans
        (abs_le.mp (Q.abs_apply_le_norm s a)).2

@[simp] theorem qStateValueBM_apply (Q : BoundedCaratheodory S A) (s : S) :
    M.qStateValueBM Q s =
      ParametricOptimization.minimumValue M.admissible (Function.uncurry Q) s := rfl

theorem qStateValueBM_le (Q : BoundedCaratheodory S A) (s : S) {a : A}
    (ha : a ∈ M.admissible s) : M.qStateValueBM Q s ≤ Q s a :=
  csInf_le ((M.isCompact_admissible s).image_of_continuousOn
    (Q.continuous_right s).continuousOn).bddBelow ⟨a, ha, rfl⟩

theorem norm_qStateValueBM_sub_le (Q R : BoundedCaratheodory S A) :
    ‖M.qStateValueBM Q - M.qStateValueBM R‖ ≤ ‖Q - R‖ :=
  (BoundedMeasurable.norm_le_iff (norm_nonneg _)).mpr fun s ↦
    M.abs_minimumValue_sub_le (Q.continuous_right s).continuousOn
      (R.continuous_right s).continuousOn (fun a _ ↦ (Q - R).abs_apply_le_norm s a)

/-- The Q-Bellman optimality operator on `BoundedCaratheodory S A`. -/
noncomputable def qOperatorBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q : BoundedCaratheodory S A) :
    BoundedCaratheodory S A :=
  M.actionValueBM hcost_cont hker (M.qStateValueBM Q)

theorem qStateValueBM_actionValueBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    M.qStateValueBM (M.actionValueBM hcost_cont hker v) =
      M.bellmanOperatorBM hcost_cont hker v := rfl

/-- **Q-Bellman optimality contraction on bounded Carathéodory functions.** On an arbitrary
measurable state space `S` and Polish Borel action space `A`, `M.qOperatorBM` is a
`discount`-contraction on `BoundedCaratheodory S A` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value optimality"
  (relation := generalizes)]
theorem qOperatorBM_contracting (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    ContractingWith M.discount (M.qOperatorBM hcost_cont hker) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun Q R ↦ ?_⟩
  rw [BoundedCaratheodory.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s a
  rw [dist_eq_norm]
  exact (M.abs_actionValue_sub_le (M.qStateValueBM Q) (M.qStateValueBM R) s a).trans
    (mul_le_mul_of_nonneg_left (M.norm_qStateValueBM_sub_le Q R) M.discount_nonneg)

/-- Unique bounded Carathéodory optimal Q-function constructed by Banach's fixed-point theorem. -/
noncomputable def optimalQBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) : BoundedCaratheodory S A :=
  (M.qOperatorBM_contracting hcost_cont hker).fixedPoint (M.qOperatorBM hcost_cont hker)

theorem optimalQBM_fixed (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.qOperatorBM hcost_cont hker (M.optimalQBM hcost_cont hker) =
      M.optimalQBM hcost_cont hker :=
  (M.qOperatorBM_contracting hcost_cont hker).fixedPoint_isFixedPt

theorem optimalQBM_unique (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {Q : BoundedCaratheodory S A}
    (hQ : M.qOperatorBM hcost_cont hker Q = Q) :
    Q = M.optimalQBM hcost_cont hker :=
  (M.qOperatorBM_contracting hcost_cont hker).fixedPoint_unique hQ

/-- The statewise infimum of `optimalQBM` recovers the optimal state value `optimalValueBM`. -/
theorem qStateValueBM_optimalQBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.qStateValueBM (M.optimalQBM hcost_cont hker) = M.optimalValueBM hcost_cont hker := by
  apply M.optimalValueBM_unique hcost_cont hker
  rw [← M.qStateValueBM_actionValueBM hcost_cont hker, ← qOperatorBM,
    M.optimalQBM_fixed hcost_cont hker]

/-- `optimalQBM` equals the one-step action value of `optimalValueBM`. -/
theorem optimalQBM_eq_actionValue (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.optimalQBM hcost_cont hker =
      M.actionValueBM hcost_cont hker (M.optimalValueBM hcost_cont hker) := by
  rw [← M.optimalQBM_fixed hcost_cont hker, qOperatorBM,
    M.qStateValueBM_optimalQBM hcost_cont hker]

/-- Extract a measurable deterministic admissible greedy policy for any bounded Carathéodory
Q-function via measurable Berge selection (Castaing + Kuratowski–Ryll-Nardzewski). -/
theorem exists_measurable_qGreedyBM (Q : BoundedCaratheodory S A) :
    ∃ (f : S → A), Measurable f ∧ (∀ s, f s ∈ M.admissible s) ∧
      ∀ s, Q s (f s) = M.qStateValueBM Q s := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    Q.measurable_left Q.continuous_right
  exact ⟨f, hf, fun s ↦ (hmin s).1, fun s ↦ (hmin s).2⟩

/-- **Optimal greedy policy recovery and approximate-Q suboptimality bound.** For any bounded
Carathéodory Q-function `Q`, measurable Berge selection extracts a deterministic admissible policy
`f : S → A` whose discounted return satisfies
`V^f(μ) ≤ ∫ v* dμ + 2 ‖Q - Q*‖ / (1 - γ)` for every initial probability measure `μ`
[puterman1994].
In particular, taking `Q = Q*` gives exact optimality against all admissible full-history
policies. -/
@[main_result, cite puterman1994 "Chapter 6, approximate greedy action-value policy"
  (relation := generalizes)]
theorem exists_qGreedyBM_suboptimality_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q : BoundedCaratheodory S A) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, Q s (f s) = M.qStateValueBM Q s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ ≤
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ +
            2 * ‖Q - M.optimalQBM hcost_cont hker‖ / (1 - (M.discount : ℝ))) := by
  set vstar := M.optimalValueBM hcost_cont hker
  set Qstar := M.optimalQBM hcost_cont hker
  set ε := ‖Q - Qstar‖
  obtain ⟨f, hf, hmem, hgreedy⟩ := M.exists_measurable_qGreedyBM Q
  have hQstar_eq (s : S) (a : A) : Qstar s a = M.actionValue vstar s a :=
    congrArg (fun u : BoundedCaratheodory S A ↦ u s a)
      (M.optimalQBM_eq_actionValue hcost_cont hker)
  have hvstar_eq (s : S) : M.qStateValueBM Qstar s = vstar s :=
    congrArg (fun u : BoundedMeasurable S ↦ u s) (M.qStateValueBM_optimalQBM hcost_cont hker)
  have hpoint (s : S) : M.actionValue vstar s (f s) ≤ vstar s + 2 * ε := by
    obtain ⟨aopt, _, haopt⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) (Qstar.continuous_right s).continuousOn
    have haopt_mem : aopt ∈ M.admissible s := ‹_›
    have hopt_val : Qstar s aopt = vstar s := by
      rw [← hvstar_eq s]
      exact (show IsLeast (Qstar s '' M.admissible s) (Qstar s aopt) from
        ⟨⟨aopt, haopt_mem, rfl⟩,
          by rintro _ ⟨b, hb, rfl⟩; exact haopt hb⟩).csInf_eq.symm
    have h1 := (abs_sub_le_iff.mp ((Q - Qstar).abs_apply_le_norm s (f s))).2
    have h2 := (abs_sub_le_iff.mp ((Q - Qstar).abs_apply_le_norm s aopt)).1
    have hmin : Q s (f s) ≤ Q s aopt := by
      rw [hgreedy s]
      exact M.qStateValueBM_le Q s haopt_mem
    have hq : M.actionValue vstar s (f s) = Qstar s (f s) := (hQstar_eq s (f s)).symm
    change Qstar s (f s) - Q s (f s) ≤ ε at h1
    change Q s aopt - Qstar s aopt ≤ ε at h2
    linarith [h1, h2, hmin, hopt_val, hq]
  have hsub (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ ≤
        ∫ s, vstar s ∂μ + 2 * ε / (1 - (M.discount : ℝ)) := by
    let w : BoundedMeasurable S :=
      vstar + BoundedMeasurable.const S (2 * ε / (1 - (M.discount : ℝ)))
    have hconst_int : ∫ s, w s ∂μ =
        ∫ s, vstar s ∂μ + 2 * ε / (1 - (M.discount : ℝ)) := by
      change ∫ s, (vstar s + 2 * ε / (1 - (M.discount : ℝ))) ∂μ = _
      rw [integral_add (vstar.integrable μ) (integrable_const _), integral_const]
      simp
    have hbell_det (s : S) :
        M.cost s (f s) + M.discount * ∫ s', w s' ∂M.transition (s, f s) ≤ w s := by
      have hw_int : ∫ s', w s' ∂M.transition (s, f s) =
          ∫ s', vstar s' ∂M.transition (s, f s) + 2 * ε / (1 - (M.discount : ℝ)) := by
        change ∫ s', (vstar s' + 2 * ε / (1 - (M.discount : ℝ))) ∂M.transition (s, f s) = _
        rw [integral_add (vstar.integrable _) (integrable_const _), integral_const]
        simp
      have halg : 2 * ε + (M.discount : ℝ) * (2 * ε / (1 - (M.discount : ℝ))) =
          2 * ε / (1 - (M.discount : ℝ)) := by
        have hne := M.one_sub_discount_pos.ne'
        field_simp [hne]
        ring
      change _ ≤ vstar s + 2 * ε / (1 - (M.discount : ℝ))
      rw [hw_int]
      have hp : M.cost s (f s) + (M.discount : ℝ) * ∫ s', vstar s' ∂M.transition (s, f s) ≤
          vstar s + 2 * ε := hpoint s
      linarith [hp, halg]
    -- Apply upper verification to the single-action admissible MDP restricted to `f`
    have hm_int : Measurable (fun p : S × A ↦ ∫ s', w s' ∂M.transition p) :=
      ((w.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
    have hstep (n : ℕ) :
        M.stageCost (deterministicPolicy f hf) μ n +
          M.discount * ∫ ω, w (ω (n + 1)).1
            ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ ≤
          ∫ ω, w (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
      have hdet : ∀ᵐ ω ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ,
          (ω n).2 = f (ω n).1 := by
        have hG : MeasurableSet {p : S × A | p.2 = f p.1} :=
          measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
        rw [ae_iff]
        change (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
          ((fun ω : ℕ → S × A ↦ ω n) ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0
        rw [← Measure.map_apply (measurable_pi_apply n) hG.compl]
        change (M.jointMarginal (stationaryPolicy (Kernel.deterministic f hf)) μ n)
          {p : S × A | p.2 = f p.1}ᶜ = 0
        rw [M.jointMarginal_stationary_eq_compProd, Measure.compProd_apply hG.compl]
        have hz (s : S) :
            Kernel.deterministic f hf s (Prod.mk s ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0 := by
          rw [Kernel.deterministic_apply,
            Measure.dirac_apply' _ (measurable_prodMk_left hG.compl)]
          simp
        simp_rw [hz]; simp
      have hw_n : Integrable (fun ω : ℕ → S × A ↦ w (ω n).1)
          (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) :=
        Integrable.of_bound
          (w.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
          ‖w‖ (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using w.abs_apply_le_norm (ω n).1)
      have hq_n : Integrable (fun ω : ℕ → S × A ↦ ∫ s', w s' ∂M.transition (ω n))
          (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) :=
        Integrable.of_bound
          (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖w‖
          (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using w.abs_integral_le_norm (M.transition (ω n)))
      have hmono :
          ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', w s' ∂M.transition (ω n))
              ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ ≤
            ∫ ω, w (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
        refine integral_mono_ae ((M.integrable_stageCost _ μ n).add (hq_n.const_mul _)) hw_n ?_
        filter_upwards [hdet] with ω hω
        have hpair : ω n = ((ω n).1, f (ω n).1) := Prod.ext rfl hω
        rw [hpair]
        exact hbell_det (ω n).1
      rw [integral_add (M.integrable_stageCost _ μ n) (hq_n.const_mul _),
        integral_const_mul, ← M.integral_nextState_trajectoryMeasure _ μ w n] at hmono
      exact hmono
    have htele (N : ℕ) :
        ∑ n ∈ Finset.range N,
          (M.discount : ℝ) ^ n * M.stageCost (deterministicPolicy f hf) μ n ≤
          ∫ ω, w (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ -
            (M.discount : ℝ) ^ N *
              ∫ ω, w (ω N).1
                ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
      induction N with
      | zero => simp
      | succ N ih =>
        have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
        rw [Finset.sum_range_succ, pow_succ]
        linarith
    have h0 : ∫ ω, w (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ =
        ∫ s, w s ∂μ := by
      conv_rhs => rw [← M.stateMarginal_zero (deterministicPolicy f hf) μ]
      rw [stateMarginal,
        integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
          (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
          w.stronglyMeasurable.aestronglyMeasurable]
    have hrem_tend : Tendsto
        (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
          ∫ ω, w (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ ?_)
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
            M.discount_lt_one_real).mul_const ‖w‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
      have hbd :
          |∫ ω, w (ω N).1
            ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ| ≤ ‖w‖ := by
        calc
          |∫ ω, w (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ|
              = |∫ s, w s ∂M.stateMarginal (deterministicPolicy f hf) μ N| := by
                rw [stateMarginal,
                  integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                    (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                    w.stronglyMeasurable.aestronglyMeasurable]
          _ ≤ ‖w‖ := w.abs_integral_le_norm _
      exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
    rw [← hconst_int]
    refine le_of_tendsto_of_tendsto
      (M.summable_discounted_stageCost (deterministicPolicy f hf) μ).hasSum.tendsto_sum_nat
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend)
      (Eventually.of_forall fun N ↦ ?_)
    rw [← h0]; exact htele N
  exact ⟨f, hf, hmem, hgreedy, hsub⟩

end CaratheodoryQ

/-! ### Helper: deterministic Bellman upper verification on arbitrary measurable `S` -/

/-- Upper Bellman verification inequality specialized to a deterministic stationary policy `f`
(requiring the Bellman inequality only at the selected action `f s`, not at all `a ∈ Γ(s)`). -/
theorem discountedReturn_deterministicPolicy_le_of_bellman_ge
    [BorelSpace A] [PolishSpace A]
    (μ : Measure S) [IsProbabilityMeasure μ] (w : BoundedMeasurable S)
    {f : S → A} (hf : Measurable f)
    (hw : ∀ s, M.cost s (f s) + M.discount * ∫ s', w s' ∂M.transition (s, f s) ≤ w s) :
    M.discountedReturn (deterministicPolicy f hf) μ ≤ ∫ s, w s ∂μ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', w s' ∂M.transition p) :=
    ((w.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hstep (n : ℕ) :
      M.stageCost (deterministicPolicy f hf) μ n +
        M.discount * ∫ ω, w (ω (n + 1)).1
          ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ ≤
        ∫ ω, w (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
    have hdet : ∀ᵐ ω ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ,
        (ω n).2 = f (ω n).1 := by
      have hG : MeasurableSet {p : S × A | p.2 = f p.1} :=
        measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
      rw [ae_iff]
      change (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
        ((fun ω : ℕ → S × A ↦ ω n) ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply n) hG.compl]
      change (M.jointMarginal (stationaryPolicy (Kernel.deterministic f hf)) μ n)
        {p : S × A | p.2 = f p.1}ᶜ = 0
      rw [M.jointMarginal_stationary_eq_compProd, Measure.compProd_apply hG.compl]
      have hz (s : S) :
          Kernel.deterministic f hf s (Prod.mk s ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0 := by
        rw [Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurable_prodMk_left hG.compl)]
        simp
      simp_rw [hz]; simp
    have hw_n : Integrable (fun ω : ℕ → S × A ↦ w (ω n).1)
        (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) :=
      Integrable.of_bound
        (w.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
        ‖w‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using w.abs_apply_le_norm (ω n).1)
    have hq_n : Integrable (fun ω : ℕ → S × A ↦ ∫ s', w s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) :=
      Integrable.of_bound
        (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖w‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using w.abs_integral_le_norm (M.transition (ω n)))
    have hmono :
        ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', w s' ∂M.transition (ω n))
            ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ ≤
          ∫ ω, w (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
      refine integral_mono_ae ((M.integrable_stageCost _ μ n).add (hq_n.const_mul _)) hw_n ?_
      filter_upwards [hdet] with ω hω
      have hpair : ω n = ((ω n).1, f (ω n).1) := Prod.ext rfl hω
      rw [hpair]
      exact hw (ω n).1
    rw [integral_add (M.integrable_stageCost _ μ n) (hq_n.const_mul _),
      integral_const_mul, ← M.integral_nextState_trajectoryMeasure _ μ w n] at hmono
    exact hmono
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N,
        (M.discount : ℝ) ^ n * M.stageCost (deterministicPolicy f hf) μ n ≤
        ∫ ω, w (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ -
          (M.discount : ℝ) ^ N *
            ∫ ω, w (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h0 : ∫ ω, w (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ =
      ∫ s, w s ∂μ := by
    conv_rhs => rw [← M.stateMarginal_zero (deterministicPolicy f hf) μ]
    rw [stateMarginal,
      integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        w.stronglyMeasurable.aestronglyMeasurable]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
        ∫ ω, w (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖w‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd :
        |∫ ω, w (ω N).1
          ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ| ≤ ‖w‖ := by
      calc
        |∫ ω, w (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ|
            = |∫ s, w s ∂M.stateMarginal (deterministicPolicy f hf) μ N| := by
              rw [stateMarginal,
                integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                  (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                  w.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖w‖ := w.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  refine le_of_tendsto_of_tendsto
    (M.summable_discounted_stageCost (deterministicPolicy f hf) μ).hasSum.tendsto_sum_nat
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend)
    (Eventually.of_forall fun N ↦ ?_)
  rw [← h0]; exact htele N

/-! ### Regime 2: Weakly continuous / Feller Q-Bellman theory -/

section FellerQ

variable [TopologicalSpace S] [OpensMeasurableSpace S]

/-- Statewise infimum of a bounded continuous Q-function over `M.admissible s`, returning a
bounded continuous state value via Berge's maximum theorem (`berge_continuous_minimumValue`). -/
noncomputable def qStateValueCB (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q : (S × A) →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨ParametricOptimization.minimumValue M.admissible Q,
      ParametricOptimization.berge_continuous_minimumValue M.admissible Q
        M.isCompact_admissible M.nonempty_admissible hu hl Q.continuous.continuousOn⟩
    (2 * ‖Q‖)
    (fun s t ↦ by
      have hval (u : S) : |ParametricOptimization.minimumValue M.admissible Q u| ≤ ‖Q‖ := by
        have hc : ContinuousOn (fun a ↦ Q (u, a)) (M.admissible u) :=
          (Q.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · refine le_csInf ((M.nonempty_admissible u).image _) ?_
          rintro _ ⟨a, _, rfl⟩
          exact (abs_le.mp (by
            simpa only [Real.norm_eq_abs] using
              BoundedContinuousFunction.norm_coe_le_norm Q (u, a))).1
        · obtain ⟨a, ha⟩ := M.nonempty_admissible u
          exact (csInf_le ((M.isCompact_admissible u).image_of_continuousOn hc).bddBelow
            ⟨a, ha, rfl⟩).trans (abs_le.mp (by
            simpa only [Real.norm_eq_abs] using
              BoundedContinuousFunction.norm_coe_le_norm Q (u, a))).2
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        change |ParametricOptimization.minimumValue M.admissible Q s| +
          |ParametricOptimization.minimumValue M.admissible Q t| ≤ _
        linarith [hval s, hval t]))

omit [OpensMeasurableSpace S] in
@[simp] theorem qStateValueCB_apply (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q : (S × A) →ᵇ ℝ) (s : S) :
    M.qStateValueCB hu hl Q s = ParametricOptimization.minimumValue M.admissible Q s := rfl

omit [OpensMeasurableSpace S] in
theorem norm_qStateValueCB_sub_le (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q R : (S × A) →ᵇ ℝ) :
    ‖M.qStateValueCB hu hl Q - M.qStateValueCB hu hl R‖ ≤ ‖Q - R‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s ↦ ?_
  have h := M.abs_minimumValue_sub_le (f := fun s a ↦ Q (s, a)) (g := fun s a ↦ R (s, a))
    (Q.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (R.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun a _ ↦ by
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
        BoundedContinuousFunction.norm_coe_le_norm (Q - R) (s, a))
  have hQ : Function.uncurry (fun s a ↦ Q (s, a)) = (Q : S × A → ℝ) :=
    funext fun ⟨_, _⟩ ↦ rfl
  have hR : Function.uncurry (fun s a ↦ R (s, a)) = (R : S × A → ℝ) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [hQ, hR] at h
  simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply, qStateValueCB_apply] using h

/-- Embed the one-step action value of a bounded continuous function into `(S × A) →ᵇ ℝ`. -/
noncomputable def actionValueCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (v : S →ᵇ ℝ) : (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨Function.uncurry (M.actionValue v), M.continuous_actionValue_feller hcost hker v⟩
    (2 * (M.costBound + M.discount * ‖v‖))
    (fun p q ↦ by
      have hval (r : S × A) :
          |M.actionValue v r.1 r.2| ≤ M.costBound + M.discount * ‖v‖ := by
        have h := M.abs_actionValue_le (BoundedMeasurable.ofBoundedContinuous v) r.1 r.2
        have hn : ‖BoundedMeasurable.ofBoundedContinuous v‖ ≤ ‖v‖ :=
          (BoundedMeasurable.norm_le_iff (norm_nonneg v)).mpr fun s' ↦ by
            simpa only [Real.norm_eq_abs, BoundedMeasurable.ofBoundedContinuous_apply] using
              BoundedContinuousFunction.norm_coe_le_norm v s'
        exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn M.discount_nonneg) _)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        change |M.actionValue v p.1 p.2| + |M.actionValue v q.1 q.2| ≤ _
        linarith [hval p, hval q]))

@[simp] theorem actionValueCB_apply (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (v : S →ᵇ ℝ) (p : S × A) :
    M.actionValueCB hcost hker v p = M.actionValue v p.1 p.2 := rfl

/-- The Q-Bellman optimality operator on `(S × A) →ᵇ ℝ` in the weakly continuous (Feller)
regime. -/
noncomputable def qOperatorCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q : (S × A) →ᵇ ℝ) : (S × A) →ᵇ ℝ :=
  M.actionValueCB hcost hker (M.qStateValueCB hu hl Q)

theorem qStateValueCB_actionValueCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v : S →ᵇ ℝ) :
    M.qStateValueCB hu hl (M.actionValueCB hcost hker v) =
      M.bellmanOperatorCB hcost hker hu hl v := rfl

/-- **Q-Bellman optimality contraction on bounded continuous functions (Feller / Maitra).** Under
a weakly continuous transition kernel, jointly continuous bounded cost, and continuous compact
nonempty admissible actions, `M.qOperatorCB` is a `discount`-contraction on `(S × A) →ᵇ ℝ`
[maitra1968]. This differs from [maitra1968] by assuming continuity rather than semicontinuity. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem qOperatorCB_contracting (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    ContractingWith M.discount (M.qOperatorCB hcost hker hu hl) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun Q R ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro p
  simpa only [Real.dist_eq, Real.norm_eq_abs, qOperatorCB, actionValueCB_apply, dist_eq_norm] using
    (M.abs_actionValue_sub_le_bcf (M.qStateValueCB hu hl Q) (M.qStateValueCB hu hl R) p.1 p.2).trans
      (mul_le_mul_of_nonneg_left (M.norm_qStateValueCB_sub_le hu hl Q R) M.discount_nonneg)

/-- Unique bounded continuous optimal Q-function in the weakly continuous (Feller) regime. -/
noncomputable def optimalQCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) : (S × A) →ᵇ ℝ :=
  (M.qOperatorCB_contracting hcost hker hu hl).fixedPoint (M.qOperatorCB hcost hker hu hl)

theorem optimalQCB_fixed (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    M.qOperatorCB hcost hker hu hl (M.optimalQCB hcost hker hu hl) =
      M.optimalQCB hcost hker hu hl :=
  (M.qOperatorCB_contracting hcost hker hu hl).fixedPoint_isFixedPt

theorem optimalQCB_unique (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) {Q : (S × A) →ᵇ ℝ}
    (hQ : M.qOperatorCB hcost hker hu hl Q = Q) :
    Q = M.optimalQCB hcost hker hu hl :=
  (M.qOperatorCB_contracting hcost hker hu hl).fixedPoint_unique hQ

/-- The statewise infimum of `optimalQCB` recovers `optimalValueCB`. -/
theorem qStateValueCB_optimalQCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    M.qStateValueCB hu hl (M.optimalQCB hcost hker hu hl) =
      M.optimalValueCB hcost hker hu hl := by
  apply M.optimalValueCB_unique hcost hker hu hl
  rw [← M.qStateValueCB_actionValueCB hcost hker hu hl, ← qOperatorCB,
    M.optimalQCB_fixed hcost hker hu hl]

/-- `optimalQCB` equals the one-step action value of `optimalValueCB`. -/
theorem optimalQCB_eq_actionValue (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    M.optimalQCB hcost hker hu hl =
      M.actionValueCB hcost hker (M.optimalValueCB hcost hker hu hl) := by
  rw [← M.optimalQCB_fixed hcost hker hu hl, qOperatorCB,
    M.qStateValueCB_optimalQCB hcost hker hu hl]

end FellerQ

end GeneralMDP

end OptimizationDynamics
