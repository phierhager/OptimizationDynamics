/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Finite
import OptimizationDynamics.Game.Transport.Compact
import OptimizationDynamics.Prox.FenchelRockafellar
import OptimizationDynamics.Meta.Provenance

/-!
# Finite Kantorovich dual attainment and complementary slackness

Original nonnegative marginals of equal mass and any signed finite cost matrix
construct feasible row/column potentials attaining the actual primal transport
value. Positive product couplings discharge the existing convex-duality engine's
qualification. Positive-support reduction handles zero rows and columns; zero
mass and empty index types are included separately. Original coupling and cost
notions are retained throughout.
-/

@[expose] public section
noncomputable section
open Finset hiding Ici mem_Ici
open Set Filter Topology OptimizationDynamics.ConvexDuality
namespace OptimizationDynamics.Transport
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Feasible Kantorovich row and column potentials for the original finite ground cost. -/
def IsDualFeasible (c : α → β → ℝ) (u : α → ℝ) (v : β → ℝ) : Prop :=
  ∀ a b, u a + v b ≤ c a b

/-- The finite Kantorovich dual objective for original row and column marginals. -/
def dualTransportValue (p : α → ℝ) (q : β → ℝ) (u : α → ℝ) (v : β → ℝ) : ℝ :=
  (∑ a, p a * u a) + ∑ b, q b * v b

/-- Every feasible potential pair bounds the cost of each original coupling. -/
theorem IsCoupling.dualTransportValue_le {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    (hπ : IsCoupling p q π) {c : α → β → ℝ} {u : α → ℝ} {v : β → ℝ}
    (hdual : IsDualFeasible c u v) : dualTransportValue p q u v ≤ transportCost c π := by
  rw [dualTransportValue, ← hπ.transportCost_add_potentials u v]
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (hdual a b) (hπ.1 a b)

private def costMap (c : α → β → ℝ) : StrongDual ℝ (α → β → ℝ) :=
  ∑ a, ∑ b, c a b •
    (ContinuousLinearMap.proj b : (β → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : (α → β → ℝ) →L[ℝ] (β → ℝ))

private lemma costMap_apply (c π : α → β → ℝ) : costMap c π = transportCost c π := by
  simp [costMap, transportCost, mul_comm]

private def margins (p : α → ℝ) (q : β → ℝ) : Set (α → β → ℝ) :=
  {π | (∀ a, ∑ b, π a b = p a) ∧ ∀ b, ∑ a, π a b = q b}

private lemma convex_margins (p : α → ℝ) (q : β → ℝ) : Convex ℝ (margins p q) := by
  intro π hπ ρ hρ a b ha hb hab
  constructor
  · intro i
    change (∑ j, (a * π i j + b * ρ i j)) = p i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hπ.1, hρ.1, ← add_mul, hab, one_mul]
  · intro j
    change (∑ i, (a * π i j + b * ρ i j)) = q j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hπ.2, hρ.2, ← add_mul, hab, one_mul]

private lemma coupling_set (p : α → ℝ) (q : β → ℝ) :
    margins p q ∩ (ContinuousLinearMap.id ℝ (α → β → ℝ)) ⁻¹' Ici 0 =
      {π | IsCoupling p q π} := by
  ext π
  change ((∀ a, ∑ b, π a b = p a) ∧ (∀ b, ∑ a, π a b = q b)) ∧ (0 ≤ π) ↔ _
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨h, hp⟩⟩

/-- The existing convex duality engine constructs an actual normal functional;
strict positivity is discharged for the original coupling, not supplied as a multiplier. -/
private lemma normal_certificate {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    {π₀ : α → β → ℝ} (hπ₀ : IsCoupling p q π₀) (hpos : ∀ a b, 0 < π₀ a b)
    (hπ : IsCoupling p q π) (c : α → β → ℝ)
    (hmin : IsMinOn (transportCost c) {ρ | IsCoupling p q ρ} π) :
    ∃ L : StrongDual ℝ (α → β → ℝ),
      (∀ ρ ∈ margins p q, transportCost c π - L (ρ - π) ≤ transportCost c ρ) ∧
      ∀ ρ : α → β → ℝ, 0 ≤ ρ → L (ρ - π) ≤ 0 := by
  have hqual : ∀ᶠ ρ : α → β → ℝ in 𝓝 π₀, ρ ∈ Ici 0 ∧ (0 : ℝ) ≤ 0 := by
    have hpos' : ∀ᶠ ρ : α → β → ℝ in 𝓝 π₀, ∀ a b, 0 ≤ ρ a b := by
      apply Filter.eventually_all.mpr
      intro a
      apply Filter.eventually_all.mpr
      intro b
      exact ((continuous_apply b).comp (continuous_apply a)).continuousAt.eventually
        (le_mem_nhds (hpos a b))
    filter_upwards [hpos'] with ρ hρ
    exact ⟨hρ, le_refl _⟩
  have hf : ConvexOn ℝ (margins p q) (transportCost c) := by
    have heq : (costMap c : (α → β → ℝ) → ℝ) = transportCost c := funext (costMap_apply c)
    rw [← heq]
    exact (costMap c).convexOn (convex_margins p q)
  have hg : ConvexOn ℝ (Ici (0 : α → β → ℝ)) (fun _ ↦ (0 : ℝ)) :=
    convexOn_const _ (convex_Ici _)
  have hmin' : IsMinOn (fun ρ ↦ transportCost c ρ + (0 : ℝ))
      (margins p q ∩ (ContinuousLinearMap.id ℝ (α → β → ℝ)) ⁻¹' Ici 0) π := by
    simpa only [coupling_set, add_zero] using hmin
  obtain ⟨L, hL, hN⟩ :=
    (isMinOn_add_comp_iff_exists_dual hf hg (ContinuousLinearMap.id ℝ (α → β → ℝ))
      hπ₀.2 hqual hπ.2 hπ.1).mp hmin'
  exact ⟨L, hL, fun ρ hρ ↦ by simpa only [zero_add, ContinuousLinearMap.id_apply] using hN ρ hρ⟩

variable [DecidableEq α] [DecidableEq β]

private def cell (a : α) (b : β) : α → β → ℝ :=
  fun i j ↦ if i = a then if j = b then 1 else 0 else 0

omit [Fintype α] [Fintype β] in
private lemma cell_nonneg (a : α) (b : β) : 0 ≤ cell a b := by
  classical
  intro i j
  simp only [cell]
  split_ifs <;> norm_num

omit [Fintype α] in
private lemma cell_row (a : α) (b : β) (i : α) :
    ∑ j, cell a b i j = if i = a then 1 else 0 := by
  classical
  by_cases hi : i = a <;> simp [cell, hi]

omit [Fintype β] in
private lemma cell_col (a : α) (b : β) (j : β) :
    ∑ i, cell a b i j = if j = b then 1 else 0 := by
  classical
  by_cases hj : j = b <;> simp [cell, hj]

private lemma costMap_cell (c : α → β → ℝ) (a : α) (b : β) : costMap c (cell a b) = c a b := by
  classical
  simp [costMap_apply, transportCost, cell, ite_mul]

omit [DecidableEq α] [DecidableEq β] in
private lemma cost_normal_annihilate {p : α → ℝ} {q : β → ℝ} {π d : α → β → ℝ}
    (hπ : π ∈ margins p q) (hd₁ : ∀ a, ∑ b, d a b = 0) (hd₂ : ∀ b, ∑ a, d a b = 0)
    (c : α → β → ℝ) (L : StrongDual ℝ (α → β → ℝ))
    (hL : ∀ ρ ∈ margins p q, transportCost c π - L (ρ - π) ≤ transportCost c ρ) :
    (costMap c + L) d = 0 := by
  have hp : π + d ∈ margins p q := by
    constructor
    · intro a; simpa only [Pi.add_apply, sum_add_distrib, hd₁, add_zero] using hπ.1 a
    · intro b; simpa only [Pi.add_apply, sum_add_distrib, hd₂, add_zero] using hπ.2 b
  have hm : π - d ∈ margins p q := by
    constructor
    · intro a; simpa only [Pi.sub_apply, sum_sub_distrib, hd₁, sub_zero] using hπ.1 a
    · intro b; simpa only [Pi.sub_apply, sum_sub_distrib, hd₂, sub_zero] using hπ.2 b
  have hplus := hL (π + d) hp
  have hminus := hL (π - d) hm
  rw [← costMap_apply c π, ← costMap_apply c (π + d)] at hplus
  rw [← costMap_apply c π, ← costMap_apply c (π - d)] at hminus
  rw [add_sub_cancel_left, map_add] at hplus
  rw [show π - d - π = -d by abel, map_sub, map_neg] at hminus
  change costMap c d + L d = 0
  linarith

omit [DecidableEq α] [DecidableEq β] in
private lemma potentials_of_normal {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    (hπ : IsCoupling p q π) (c : α → β → ℝ) (L : StrongDual ℝ (α → β → ℝ))
    (hL : ∀ ρ ∈ margins p q, transportCost c π - L (ρ - π) ≤ transportCost c ρ)
    (hN : ∀ ρ : α → β → ℝ, 0 ≤ ρ → L (ρ - π) ≤ 0) (a₀ : α) (b₀ : β) :
    ∃ u : α → ℝ, ∃ v : β → ℝ,
      (∀ a b, u a + v b ≤ c a b) ∧ dualTransportValue p q u v = transportCost c π := by
  classical
  let A := costMap c + L
  let u := fun a ↦ A (cell a b₀)
  let v := fun b ↦ A (cell a₀ b) - A (cell a₀ b₀)
  have hrep (a : α) (b : β) : A (cell a b) = u a + v b := by
    let d := cell a b - cell a b₀ - cell a₀ b + cell a₀ b₀
    have hd₁ : ∀ i, ∑ j, d i j = 0 := by
      intro i
      simp only [d, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, cell_row]
      ring
    have hd₂ : ∀ j, ∑ i, d i j = 0 := by
      intro j
      simp only [d, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, cell_col]
      ring
    have hh := cost_normal_annihilate hπ.2 hd₁ hd₂ c L hL
    change A d = 0 at hh
    simp only [d, map_add, map_sub] at hh
    dsimp [u, v]
    linarith
  have hNcell (a : α) (b : β) : L (cell a b) ≤ 0 := by
    have hh := hN (π + cell a b) (add_nonneg hπ.1 (cell_nonneg a b))
    rwa [add_sub_cancel_left] at hh
  have hNπ : L π = 0 := by
    have h₁ := hN 0 le_rfl
    have h₂ := hN (π + π) (add_nonneg hπ.1 hπ.1)
    simp only [zero_sub, map_neg, add_sub_cancel_left] at h₁ h₂
    linarith
  refine ⟨u, v, fun a b ↦ ?_, ?_⟩
  · rw [← hrep]
    change costMap c (cell a b) + L (cell a b) ≤ c a b
    rw [costMap_cell]
    linarith [hNcell a b]
  · have hdecomp : π = ∑ a, ∑ b, π a b • cell a b := by
      ext i j
      simp [cell, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    have heq : A π = transportCost (fun a b ↦ u a + v b) π := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul, hrep, transportCost]
    rw [hπ.transportCost_add_potentials] at heq
    unfold dualTransportValue
    rw [← heq]
    change costMap c π + L π = _
    rw [costMap_apply, hNπ, add_zero]

omit [DecidableEq α] [DecidableEq β] in
/-- Actual dual potentials for strictly positive original marginals of equal mass.
The normalized product supplies the qualification; no optimal plan or multiplier is assumed. -/
private theorem exists_dual_strict [Nonempty α] [Nonempty β]
    {p : α → ℝ} {q : β → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b)
    (hm : (∑ a, p a) = ∑ b, q b) (c : α → β → ℝ) :
    ∃ u : α → ℝ, ∃ v : β → ℝ, (∀ a b, u a + v b ≤ c a b) ∧
      dualTransportValue p q u v = optimalTransportCost p q c := by
  classical
  let M := ∑ a, p a
  let a₀ : α := Classical.arbitrary α
  let b₀ : β := Classical.arbitrary β
  have hM : 0 < M := (hp a₀).trans_le
    (single_le_sum (fun a _ ↦ (hp a).le) (mem_univ a₀))
  let π₀ := fun a b ↦ p a * q b / M
  have hπ₀ : IsCoupling p q π₀ := by
    refine ⟨fun a b ↦ (div_pos (mul_pos (hp a) (hq b)) hM).le, fun a ↦ ?_, fun b ↦ ?_⟩
    · change (∑ b, p a * q b / M) = p a
      rw [← sum_div, ← mul_sum, ← hm]
      exact mul_div_cancel_right₀ _ hM.ne'
    · change (∑ a, p a * q b / M) = q b
      rw [← sum_div, ← sum_mul]
      exact mul_div_cancel_left₀ _ hM.ne'
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling (fun a ↦ (hp a).le) (fun b ↦ (hq b).le) hm c
  have hmin : IsMinOn (transportCost c) {ρ | IsCoupling p q ρ} π := by
    intro ρ hρ
    rw [hc]
    exact optimalTransportCost_le hρ c
  obtain ⟨L, hL, hN⟩ := normal_certificate hπ₀
    (fun a b ↦ div_pos (mul_pos (hp a) (hq b)) hM) hπ c hmin
  obtain ⟨u, v, hdual, heq⟩ := potentials_of_normal hπ c L hL hN a₀ b₀
  exact ⟨u, v, hdual, heq.trans hc⟩

omit [DecidableEq α] [DecidableEq β] in
private lemma sum_support (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (hz : ∀ a, ¬P a → f a = 0) : (∑ a : {a // P a}, f a) = ∑ a, f a := by
  have hzero : (∑ a : {a // ¬P a}, f a) = 0 := sum_eq_zero fun a _ ↦ hz a a.property
  simpa only [hzero, add_zero] using Fintype.sum_subtype_add_sum_subtype P f

private def extendPlan (p : α → ℝ) (q : β → ℝ)
    (ρ : {a // 0 < p a} → {b // 0 < q b} → ℝ) : α → β → ℝ := by
  classical
  exact fun a b ↦ if ha : 0 < p a then if hb : 0 < q b then ρ ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0

omit [DecidableEq α] [DecidableEq β] in
private lemma extendPlan_coupling {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    {ρ : {a // 0 < p a} → {b // 0 < q b} → ℝ}
    (hρ : IsCoupling (fun a : {a // 0 < p a} ↦ p a) (fun b : {b // 0 < q b} ↦ q b) ρ) :
    IsCoupling p q (extendPlan p q ρ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    by_cases ha : 0 < p a
    · by_cases hb : 0 < q b
      · simpa only [extendPlan, dite_eq_left ha, dite_eq_left hb] using hρ.1 ⟨a, ha⟩ ⟨b, hb⟩
      · simp [extendPlan, hb]
    · simp [extendPlan, ha]
  · intro a
    by_cases ha : 0 < p a
    · calc
        _ = ∑ b : {b // 0 < q b}, extendPlan p q ρ a b :=
          (sum_support (fun b ↦ 0 < q b) _ (fun b hb ↦ by simp [extendPlan, hb])).symm
        _ = ∑ b : {b // 0 < q b}, ρ ⟨a, ha⟩ b := by
          apply sum_congr rfl
          intro b _
          simp only [extendPlan, dite_eq_left ha, dite_eq_left b.property]
        _ = p a := hρ.2.1 ⟨a, ha⟩
    · have hpa : p a = 0 := le_antisymm (le_of_not_gt ha) (hp a)
      simp [extendPlan, hpa]
  · intro b
    by_cases hb : 0 < q b
    · calc
        _ = ∑ a : {a // 0 < p a}, extendPlan p q ρ a b :=
          (sum_support (fun a ↦ 0 < p a) _ (fun a ha ↦ by simp [extendPlan, ha])).symm
        _ = ∑ a : {a // 0 < p a}, ρ a ⟨b, hb⟩ := by
          apply sum_congr rfl
          intro a _
          simp only [extendPlan, dite_eq_left a.property, dite_eq_left hb]
        _ = q b := hρ.2.2 ⟨b, hb⟩
    · have hqb : q b = 0 := le_antisymm (le_of_not_gt hb) (hq b)
      simp [extendPlan, hqb]

omit [DecidableEq α] [DecidableEq β] in
private lemma extendPlan_cost (p : α → ℝ) (q : β → ℝ)
    (ρ : {a // 0 < p a} → {b // 0 < q b} → ℝ) (c : α → β → ℝ) :
    transportCost c (extendPlan p q ρ) =
      transportCost (fun (a : {a // 0 < p a}) (b : {b // 0 < q b}) ↦ c a b) ρ := by
  classical
  unfold transportCost
  calc
    _ = ∑ a : {a // 0 < p a}, ∑ b, extendPlan p q ρ a b * c a b :=
      (sum_support (fun a ↦ 0 < p a) _ (fun a ha ↦ by simp [extendPlan, ha])).symm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      calc
        _ = ∑ b : {b // 0 < q b}, extendPlan p q ρ a b * c a b :=
          (sum_support (fun b ↦ 0 < q b) _ (fun b hb ↦ by simp [extendPlan, hb])).symm
        _ = _ := by
          apply sum_congr rfl
          intro b _
          simp only [extendPlan, dite_eq_left a.property, dite_eq_left b.property]

omit [DecidableEq α] [DecidableEq β] in
private lemma extend_dual {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (c : α → β → ℝ)
    (u : {a // 0 < p a} → ℝ) (v : {b // 0 < q b} → ℝ)
    (hdual : ∀ a b, u a + v b ≤ c a b) :
    ∃ U : α → ℝ, ∃ V : β → ℝ, (∀ a b, U a + V b ≤ c a b) ∧
      dualTransportValue p q U V = dualTransportValue (fun a : {a // 0 < p a} ↦ p a)
        (fun b : {b // 0 < q b} ↦ q b) u v := by
  classical
  let Su := ∑ a, |u a|
  let Sv := ∑ b, |v b|
  let Sc := ∑ a, ∑ b, |c a b|
  let R := Su + Sv + Sc
  have hSu : 0 ≤ Su := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSv : 0 ≤ Sv := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSc : 0 ≤ Sc := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu (a : {a // 0 < p a}) : u a ≤ Su := by
    calc
      _ ≤ |u a| := le_abs_self _
      _ ≤ ∑ a, |u a| := single_le_sum (fun a _ ↦ abs_nonneg (u a)) (mem_univ a)
  have hv (b : {b // 0 < q b}) : v b ≤ Sv := by
    calc
      _ ≤ |v b| := le_abs_self _
      _ ≤ ∑ b, |v b| := single_le_sum (fun b _ ↦ abs_nonneg (v b)) (mem_univ b)
  have hc (a : α) (b : β) : -c a b ≤ Sc := by
    calc
      _ ≤ |c a b| := neg_le_abs _
      _ ≤ ∑ j, |c a j| := single_le_sum (fun j _ ↦ abs_nonneg (c a j)) (mem_univ b)
      _ ≤ ∑ i, ∑ j, |c i j| := single_le_sum
        (fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg (c i j)) (mem_univ a)
  let U := fun a ↦ if ha : 0 < p a then u ⟨a, ha⟩ else -R
  let V := fun b ↦ if hb : 0 < q b then v ⟨b, hb⟩ else -R
  refine ⟨U, V, ?_, ?_⟩
  · intro a b
    by_cases ha : 0 < p a
    · by_cases hb : 0 < q b
      · simpa only [U, V, dite_eq_left ha, dite_eq_left hb] using hdual ⟨a, ha⟩ ⟨b, hb⟩
      · simp only [U, V, dite_eq_left ha, dite_eq_right hb]
        dsimp [R]
        linarith [hu ⟨a, ha⟩, hc a b]
    · by_cases hb : 0 < q b
      · simp only [U, V, dite_eq_right ha, dite_eq_left hb]
        dsimp [R]
        linarith [hv ⟨b, hb⟩, hc a b]
      · simp only [U, V, dite_eq_right ha, dite_eq_right hb]
        dsimp [R]
        linarith [hc a b]
  · unfold dualTransportValue
    apply congrArg₂ (· + ·)
    · calc
        _ = ∑ a : {a // 0 < p a}, p a * U a := (sum_support (fun a ↦ 0 < p a) _
          (fun a ha ↦ by
            rw [show p a = 0 from le_antisymm (le_of_not_gt ha) (hp a), zero_mul])).symm
        _ = _ := by
          apply sum_congr rfl
          intro a _
          simp only [U, dite_eq_left a.property]
    · calc
        _ = ∑ b : {b // 0 < q b}, q b * V b := (sum_support (fun b ↦ 0 < q b) _
          (fun b hb ↦ by
            rw [show q b = 0 from le_antisymm (le_of_not_gt hb) (hq b), zero_mul])).symm
        _ = _ := by
          apply sum_congr rfl
          intro b _
          simp only [V, dite_eq_left b.property]

omit [DecidableEq α] [DecidableEq β] in
private lemma exists_pos_of_sum_ne_zero (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hM : (∑ a, p a) ≠ 0) : ∃ a, 0 < p a := by
  by_contra hn
  have hz (a : α) : p a = 0 := le_antisymm
    (le_of_not_gt (fun ha ↦ hn ⟨a, ha⟩)) (hp a)
  exact hM (by simp [hz])

omit [DecidableEq α] [DecidableEq β] in
/-- Finite Kantorovich dual attainment for arbitrary nonnegative equal masses,
including zero rows/columns, zero total mass, empty types and signed costs. -/
@[main_result, folklore]
theorem exists_kantorovich_potentials {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hm : (∑ a, p a) = ∑ b, q b) (c : α → β → ℝ) :
    ∃ u : α → ℝ, ∃ v : β → ℝ, IsDualFeasible c u v ∧
      dualTransportValue p q u v = optimalTransportCost p q c := by
  classical
  let M := ∑ a, p a
  by_cases hM : M = 0
  · have hpz (a : α) : p a = 0 := le_antisymm
      ((single_le_sum (fun a _ ↦ hp a) (mem_univ a)).trans_eq hM) (hp a)
    have hqz (b : β) : q b = 0 := le_antisymm
      ((single_le_sum (fun b _ ↦ hq b) (mem_univ b)).trans_eq (hm.symm.trans hM)) (hq b)
    obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling hp hq hm c
    have hπz : π = 0 := funext fun a ↦ funext fun b ↦ hπ.eq_zero_of_left (hpz a) b
    have hopt : optimalTransportCost p q c = 0 := by
      rw [hπz] at hc
      simpa only [transportCost, Pi.zero_apply, zero_mul, sum_const_zero] using hc.symm
    refine ⟨fun a ↦ -(∑ b, |c a b|), 0, ?_, ?_⟩
    · intro a b
      have hh := (neg_le_abs (c a b)).trans
        (single_le_sum (fun b _ ↦ abs_nonneg (c a b)) (mem_univ b))
      change -(∑ b, |c a b|) + 0 ≤ c a b
      linarith
    · simp [dualTransportValue, hpz, hqz, hopt]
  · obtain ⟨a, ha⟩ := exists_pos_of_sum_ne_zero p hp hM
    obtain ⟨b, hb⟩ := exists_pos_of_sum_ne_zero q hq (fun hq₀ ↦ hM (hm.trans hq₀))
    let : Nonempty {a // 0 < p a} := ⟨⟨a, ha⟩⟩
    let : Nonempty {b // 0 < q b} := ⟨⟨b, hb⟩⟩
    have hps : (∑ a : {a // 0 < p a}, p a) = ∑ a, p a :=
      sum_support _ _ (fun a ha ↦ le_antisymm (le_of_not_gt ha) (hp a))
    have hqs : (∑ b : {b // 0 < q b}, q b) = ∑ b, q b :=
      sum_support _ _ (fun b hb ↦ le_antisymm (le_of_not_gt hb) (hq b))
    have hms : (∑ a : {a // 0 < p a}, p a) = ∑ b : {b // 0 < q b}, q b :=
      hps.trans (hm.trans hqs.symm)
    let cs := fun (a : {a // 0 < p a}) (b : {b // 0 < q b}) ↦ c a b
    obtain ⟨u, v, hduals, hvals⟩ := exists_dual_strict
      (p := fun a : {a // 0 < p a} ↦ p a) (q := fun b : {b // 0 < q b} ↦ q b)
      (fun a ↦ a.property) (fun b ↦ b.property) hms cs
    obtain ⟨ρ, hρ, hcρ⟩ := exists_optimalCoupling
      (p := fun a : {a // 0 < p a} ↦ p a) (q := fun b : {b // 0 < q b} ↦ q b)
      (fun a ↦ a.property.le) (fun b ↦ b.property.le) hms cs
    obtain ⟨U, V, hdual, hval⟩ := extend_dual hp hq c u v hduals
    have hρ' := extendPlan_coupling hp hq hρ
    have heq : dualTransportValue p q U V = transportCost c (extendPlan p q ρ) :=
      (hval.trans hvals).trans ((extendPlan_cost p q ρ c).trans hcρ).symm
    obtain ⟨π, hπ, hcπ⟩ := exists_optimalCoupling hp hq hm c
    have hweak := IsCoupling.dualTransportValue_le hπ hdual
    rw [hcπ] at hweak
    exact ⟨U, V, hdual, le_antisymm hweak ((optimalTransportCost_le hρ' c).trans_eq heq.symm)⟩

omit [DecidableEq α] [DecidableEq β] in
/-- Weak duality for the original attained real primal value, with feasibility
explicit because the original real infimum has a junk value on empty feasible sets. -/
theorem dualTransportValue_le_optimalTransportCost {p : α → ℝ} {q : β → ℝ}
    (hfeas : ∃ π, IsCoupling p q π) {c : α → β → ℝ} {u : α → ℝ} {v : β → ℝ}
    (hdual : IsDualFeasible c u v) : dualTransportValue p q u v ≤ optimalTransportCost p q c := by
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling_of_feasible hfeas c
  exact (IsCoupling.dualTransportValue_le hπ hdual).trans_eq hc

omit [DecidableEq α] [DecidableEq β] in
/-- The exact original primal–dual gap is the total coupling-weighted slack. -/
theorem IsCoupling.transportCost_sub_dualTransportValue {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    (hπ : IsCoupling p q π) (c : α → β → ℝ) (u : α → ℝ) (v : β → ℝ) :
    transportCost c π - dualTransportValue p q u v =
      ∑ a, ∑ b, π a b * (c a b - u a - v b) := by
  unfold dualTransportValue
  rw [← hπ.transportCost_add_potentials u v]
  simp only [transportCost, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

omit [DecidableEq α] [DecidableEq β] in
/-- Equality of feasible primal and dual values is exactly complementary slackness,
including every zero entry of the original plan. -/
theorem IsCoupling.transportCost_eq_dual_iff {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    (hπ : IsCoupling p q π) {c : α → β → ℝ} {u : α → ℝ} {v : β → ℝ}
    (hdual : IsDualFeasible c u v) :
    transportCost c π = dualTransportValue p q u v ↔ ∀ a b, π a b * (c a b - u a - v b) = 0 := by
  have hn (a b) : 0 ≤ π a b * (c a b - u a - v b) :=
    mul_nonneg (hπ.1 a b) (by linarith [hdual a b])
  rw [← sub_eq_zero, IsCoupling.transportCost_sub_dualTransportValue hπ]
  constructor
  · intro h a b
    have ha := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg fun b _ ↦ hn a b)).mp h a
      (mem_univ a)
    exact (sum_eq_zero_iff_of_nonneg (fun b _ ↦ hn a b)).mp ha b (mem_univ b)
  · intro h
    exact sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ h a b

omit [DecidableEq α] [DecidableEq β] in
/-- Every actual finite transport minimizer has feasible complementary potentials,
and these potentials characterize a global minimum without strict marginal assumptions. -/
@[main_result, folklore]
theorem isMinOn_transportCost_iff_exists_dual {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}
    (hπ : IsCoupling p q π) (c : α → β → ℝ) :
    IsMinOn (transportCost c) {ρ | IsCoupling p q ρ} π ↔
      ∃ u : α → ℝ, ∃ v : β → ℝ, IsDualFeasible c u v ∧
        ∀ a b, π a b * (c a b - u a - v b) = 0 := by
  constructor
  · intro hmin
    obtain ⟨u, v, hdual, hval⟩ := exists_kantorovich_potentials
      hπ.nonneg_left hπ.nonneg_right hπ.total_mass c
    have heq : transportCost c π = optimalTransportCost p q c := by
      obtain ⟨ρ, hρ, hcρ⟩ := exists_optimalCoupling_of_feasible ⟨π, hπ⟩ c
      exact le_antisymm ((hmin hρ).trans_eq hcρ) (optimalTransportCost_le hπ c)
    exact ⟨u, v, hdual,
      (IsCoupling.transportCost_eq_dual_iff hπ hdual).mp (heq.trans hval.symm)⟩
  · rintro ⟨u, v, hdual, hslack⟩ ρ hρ
    rw [(IsCoupling.transportCost_eq_dual_iff hπ hdual).mpr hslack]
    exact IsCoupling.dualTransportValue_le hρ hdual

omit [DecidableEq α] [DecidableEq β] in
/-- The actual primal value is the greatest feasible finite dual value, and belongs
to the dual image. Both attainment and the upper bound are retained. -/
theorem isGreatest_dualTransportValue {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hm : (∑ a, p a) = ∑ b, q b) (c : α → β → ℝ) :
    IsGreatest ((fun uv : (α → ℝ) × (β → ℝ) ↦ dualTransportValue p q uv.1 uv.2) ''
      {uv | IsDualFeasible c uv.1 uv.2}) (optimalTransportCost p q c) := by
  obtain ⟨u, v, hdual, hval⟩ := exists_kantorovich_potentials hp hq hm c
  refine ⟨⟨(u, v), hdual, hval⟩, ?_⟩
  rintro _ ⟨⟨u, v⟩, hd, rfl⟩
  exact dualTransportValue_le_optimalTransportCost (exists_isCoupling_iff.mpr ⟨hp, hq, hm⟩) hd

end OptimizationDynamics.Transport
