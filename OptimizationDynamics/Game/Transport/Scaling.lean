/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Entropic
public import OptimizationDynamics.Game.Transport.Compact
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed positive finite matrix scalings

Original strictly positive kernels and marginals of equal positive finite mass
construct positive row and column factors with both prescribed marginals. Native
Brouwer is applied to an original normalized scaling map; equal mass then forces
its normalization eigenvalue to one. For the original Gibbs kernel, these factors
identify the existing entropic minimizer and derive its positivity and log potentials.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology
open OptimizationDynamics

namespace OptimizationDynamics.Transport.Scaling

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

/-- Original row factors obtained by division by the current kernel-weighted column factors. -/
def rowScale (K : α → β → ℝ) (p : α → ℝ) (b : β → ℝ) (i : α) : ℝ :=
  p i / ∑ j, K i j * b j

/-- Original column factors obtained by division by the current kernel-weighted row factors. -/
def colScale (K : α → β → ℝ) (q : β → ℝ) (a : α → ℝ) (j : β) : ℝ :=
  q j / ∑ i, K i j * a i

/-- One actual Sinkhorn row scaling followed by column scaling. -/
def step (K : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) (b : β → ℝ) : β → ℝ :=
  colScale K q (rowScale K p b)

private def normalizedStep (K : α → β → ℝ) (p : α → ℝ) (q : β → ℝ)
    (b : β → ℝ) (j : β) : ℝ := step K p q b j / ∑ k, step K p q b k

/-- The original row-normalized matrix at the supplied column factors. -/
def plan (K : α → β → ℝ) (p : α → ℝ) (b : β → ℝ) (i : α) (j : β) : ℝ :=
  rowScale K p b i * K i j * b j

/-- The actual matrix with row factors computed from one column vector and updated column factors
from another. -/
def mixedPlan (K : α → β → ℝ) (p : α → ℝ)
    (a b : β → ℝ) (i : α) (j : β) : ℝ := rowScale K p a i * K i j * b j

omit [Fintype α] [Nonempty α] [Nonempty β] in
/-- A positive original kernel and a nonnegative input of positive mass give nonzero row
denominators. -/
theorem rowDen_pos (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) (i : α) :
    0 < ∑ j, K i j * b j := by
  obtain ⟨j, hj, hjp⟩ := (sum_pos_iff_of_nonneg (fun j _ ↦ hb j)).mp hs
  exact sum_pos' (fun j _ ↦ mul_nonneg (hK i j).le (hb j)) ⟨j, hj, mul_pos (hK i j) hjp⟩

omit [Fintype α] [Nonempty α] [Nonempty β] in
/-- Strictly positive original left marginals give positive row factors. -/
theorem rowScale_pos (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i)
    {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) (i : α) :
    0 < rowScale K p b i := div_pos (hp i) (rowDen_pos K hK hb hs i)

omit [Fintype β] [Nonempty β] in
/-- Positive original kernel entries and row factors give positive column denominators. -/
theorem colDen_pos (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    {a : α → ℝ} (ha : ∀ i, 0 < a i) (j : β) : 0 < ∑ i, K i j * a i :=
  sum_pos (fun i _ ↦ mul_pos (hK i j) (ha i)) univ_nonempty

omit [Nonempty β] in
/-- The actual full scaling step preserves strictly positive column factors. -/
theorem step_pos (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) (j : β) :
    0 < step K p q b j :=
  div_pos (hq j) (colDen_pos K hK (rowScale_pos K hK p hp hb hs) j)

private theorem normalizedStep_mem (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    {b : β → ℝ} (hb : b ∈ simplex β) : normalizedStep K p q b ∈ positiveSimplex β := by
  have hs : 0 < ∑ j, b j := by rw [hb.2]; norm_num
  have ht := step_pos K hK p hp q hq hb.1 hs
  have hsum : 0 < ∑ j, step K p q b j := sum_pos (fun j _ ↦ ht j) univ_nonempty
  refine ⟨fun j ↦ div_pos (ht j) hsum, ?_⟩
  simp only [normalizedStep, ← sum_div]
  exact div_self hsum.ne'

omit [Fintype α] [Nonempty α] [Nonempty β] in
private theorem continuousAt_rowScale (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) :
    ContinuousAt (rowScale K p) b := by
  apply continuousAt_pi.2
  intro i
  exact continuousAt_const.div
    ((continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))).continuousAt)
    (rowDen_pos K hK hb hs i).ne'

omit [Nonempty β] in
private theorem continuousAt_step (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ)
    {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) :
    ContinuousAt (step K p q) b := by
  have hc : ContinuousAt (colScale K q) (rowScale K p b) := by
    apply continuousAt_pi.2
    intro j
    exact continuousAt_const.div
      ((continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))).continuousAt)
      (colDen_pos K hK (rowScale_pos K hK p hp hb hs) j).ne'
  exact hc.comp (continuousAt_rowScale K hK p hb hs)

private theorem normalizedStep_continuousOn (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j) :
    ContinuousOn (normalizedStep K p q) (simplex β) := by
  intro b hb
  have hs : 0 < ∑ j, b j := by rw [hb.2]; norm_num
  have ht := step_pos K hK p hp q hq hb.1 hs
  have hc := continuousAt_step K hK p hp q hb.1 hs
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.2
  intro j
  exact (continuousAt_pi.1 hc j).div (by
    exact tendsto_finsetSum _ fun k _ ↦ continuousAt_pi.1 hc k)
    (sum_pos (fun j _ ↦ ht j) univ_nonempty).ne'

omit [Fintype α] [Nonempty α] [Nonempty β] in
/-- Original row normalization has exactly the prescribed left marginal. -/
theorem plan_row (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) {b : β → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : 0 < ∑ j, b j) (i : α) :
    ∑ j, plan K p b i j = p i := by
  simp only [plan, mul_assoc, ← mul_sum, rowScale]
  exact div_mul_cancel₀ _ (rowDen_pos K hK hb hs i).ne'

/-- Strictly positive finite kernel and marginal data of equal mass construct positive scaling
factors with both original marginals. No scaling, inverse, optimizer or contraction is supplied.
-/
@[main_result, folklore]
theorem exists_scaling (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j)
    (hm : (∑ i, p i) = ∑ j, q j) :
    ∃ b ∈ positiveSimplex β, step K p q b = b ∧ Transport.IsCoupling p q (plan K p b) := by
  obtain ⟨b, hb, hfix⟩ := brouwer_fixedPoint convex_simplex isCompact_simplex
    ⟨simplexBarycenter β, simplexBarycenter_mem_simplex⟩
    (fun b hb ↦ positiveSimplex_subset_simplex (normalizedStep_mem K hK p hp q hq hb))
    (normalizedStep_continuousOn K hK p hp q hq)
  have hbp : b ∈ positiveSimplex β := hfix ▸ normalizedStep_mem K hK p hp q hq hb
  have hs : 0 < ∑ j, b j := by rw [hb.2]; norm_num
  have ht := step_pos K hK p hp q hq hb.1 hs
  let s := ∑ j, step K p q b j
  have hsp : 0 < s := sum_pos (fun j _ ↦ ht j) univ_nonempty
  have he (j : β) : step K p q b j = s * b j := by
    have h := congrFun hfix j
    change step K p q b j / s = b j at h
    have he := (div_eq_iff hsp.ne').mp h
    linarith
  have hcol (j : β) : q j = s * (∑ i, plan K p b i j) := by
    have hj := (div_eq_iff (colDen_pos K hK (rowScale_pos K hK p hp hb.1 hs) j).ne').mp (he j)
    change q j = s * b j * ∑ i, K i j * rowScale K p b i at hj
    rw [hj]
    simp only [plan, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have htotal : (∑ j, ∑ i, plan K p b i j) = ∑ i, p i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ plan_row K hK p hb.1 hs i
  have hmass : (∑ i, p i) = s * (∑ i, p i) := by
    rw [hm]
    conv_lhs => arg 2; ext j; rw [hcol j]
    rw [← mul_sum, htotal, hm]
  have hmp : 0 < ∑ i, p i := sum_pos (fun i _ ↦ hp i) univ_nonempty
  have hsone : s = 1 := by
    apply mul_right_cancel₀ hmp.ne'
    simpa only [one_mul] using hmass.symm
  refine ⟨b, hbp, funext fun j ↦ by rw [he, hsone, one_mul], ?_⟩
  refine ⟨fun i j ↦ (mul_pos (mul_pos (rowScale_pos K hK p hp hb.1 hs i)
    (hK i j)) (hbp.1 j)).le, plan_row K hK p hb.1 hs, fun j ↦ ?_⟩
  simpa only [hsone, one_mul] using (hcol j).symm

/-- The native finite probability weights of an original kernel row at positive factors. -/
def rowWeight (K : α → β → ℝ) (b : β → ℝ) (i : α) (j : β) : ℝ :=
  K i j * b j / ∑ k, K i k * b k

/-- The native finite probability weights of an original kernel column at positive row factors. -/
def colWeight (K : α → β → ℝ) (p : α → ℝ) (b : β → ℝ)
    (j : β) (i : α) : ℝ :=
  K i j * rowScale K p b i / ∑ k, K k j * rowScale K p b k

omit [Fintype α] [Nonempty α] in
/-- Every row of the derived averaging weights is strictly positive and sums to one. -/
theorem rowWeight_mem (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    {b : β → ℝ} (hb : ∀ j, 0 < b j) (i : α) : rowWeight K b i ∈ positiveSimplex β := by
  have hs : 0 < ∑ j, K i j * b j := sum_pos (fun j _ ↦ mul_pos (hK i j) (hb j)) univ_nonempty
  refine ⟨fun j ↦ div_pos (mul_pos (hK i j) (hb j)) hs, ?_⟩
  simp only [rowWeight, ← sum_div]
  exact div_self hs.ne'

/-- Every column of the derived averaging weights is strictly positive and sums to one. -/
theorem colWeight_mem (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) {b : β → ℝ} (hb : ∀ j, 0 < b j) (j : β) :
    colWeight K p b j ∈ positiveSimplex α := by
  have hr := rowScale_pos K hK p hp (fun j ↦ (hb j).le)
    (sum_pos (fun j _ ↦ hb j) univ_nonempty)
  have hs := colDen_pos K hK hr j
  refine ⟨fun i ↦ div_pos (mul_pos (hK i j) (hr i)) hs, ?_⟩
  simp only [colWeight, ← sum_div]
  exact div_self hs.ne'

omit [Fintype α] [Nonempty α] in
/-- Original row factors are expressed by the actual weighted mean of input factor ratios. -/
theorem rowScale_relative (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) {b : β → ℝ} (hb : ∀ j, 0 < b j) (r : β → ℝ) (i : α) :
    rowScale K p (fun j ↦ b j * r j) i =
      rowScale K p b i / (∑ j, rowWeight K b i j * r j) := by
  have hs : (∑ j, K i j * b j) ≠ 0 :=
    (sum_pos (fun j _ ↦ mul_pos (hK i j) (hb j)) univ_nonempty).ne'
  have he : (∑ j, K i j * b j) * (∑ j, rowWeight K b i j * r j) =
      ∑ j, K i j * (b j * r j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [rowWeight]
    field_simp
  dsimp only [rowScale]
  rw [← he, div_div]

/-- The actual full scaling step is a weighted harmonic mean in ratios to a fixed scaling. -/
theorem step_relative (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (r : β → ℝ) (hr : ∀ j, 0 < r j)
    (j : β) :
    step K p q (fun k ↦ b k * r k) j =
      b j * (∑ i, colWeight K p b j i / (∑ k, rowWeight K b i k * r k))⁻¹ := by
  have hrow := rowScale_pos K hK p hp (fun j ↦ (hb j).le)
    (sum_pos (fun j _ ↦ hb j) univ_nonempty)
  have hc : (∑ i, K i j * rowScale K p b i) ≠ 0 := (colDen_pos K hK hrow j).ne'
  have hm (i : α) : (∑ k, rowWeight K b i k * r k) ≠ 0 :=
    (sum_pos (fun k _ ↦ mul_pos ((rowWeight_mem K hK hb i).1 k) (hr k)) univ_nonempty).ne'
  have he : (∑ i, K i j * rowScale K p b i) *
      (∑ i, colWeight K p b j i / (∑ k, rowWeight K b i k * r k)) =
      ∑ i, K i j * rowScale K p (fun k ↦ b k * r k) i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [rowScale_relative K hK p hb r i]
    dsimp only [colWeight]
    field_simp
  have h := congrFun hfix j
  change q j / (∑ i, K i j * rowScale K p b i) = b j at h
  dsimp only [step, colScale]
  rw [← he, ← div_div, h, div_eq_mul_inv]

/-- The original column normalization has exactly the prescribed right marginal. -/
theorem mixedPlan_column (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) {a : β → ℝ}
    (ha : ∀ j, 0 < a j) (j : β) :
    ∑ i, mixedPlan K p a (step K p q a) i j = q j := by
  have hr := rowScale_pos K hK p hp (fun j ↦ (ha j).le)
    (sum_pos (fun j _ ↦ ha j) univ_nonempty)
  calc
    _ = step K p q a j * (∑ i, K i j * rowScale K p a i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by dsimp only [mixedPlan]; ring
    _ = q j := div_mul_cancel₀ _ (colDen_pos K hK hr j).ne'

/-- The original positive Gibbs kernel for a finite real cost and regularization parameter. -/
def gibbsKernel (c : α → β → ℝ) (ε : ℝ) (i : α) (j : β) : ℝ :=
  Real.exp (-c i j / ε)

omit [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] in
/-- Every finite Gibbs kernel entry is strictly positive. -/
theorem gibbsKernel_pos (c : α → β → ℝ) (ε : ℝ) (i : α) (j : β) :
    0 < gibbsKernel c ε i j := Real.exp_pos _

omit [Fintype α] [Nonempty α] in
/-- Positive factors give the actual additive log-potential identity for the original cost. -/
theorem gibbs_log_potentials (p : α → ℝ) (hp : ∀ i, 0 < p i)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) {b : β → ℝ} (hb : ∀ j, 0 < b j)
    (i : α) (j : β) :
    c i j + ε * Real.log (plan (gibbsKernel c ε) p b i j) =
      ε * Real.log (rowScale (gibbsKernel c ε) p b i) + ε * Real.log (b j) := by
  have ha := rowScale_pos (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp
    (fun j ↦ (hb j).le) (sum_pos (fun j _ ↦ hb j) univ_nonempty) i
  rw [plan, Real.log_mul (mul_ne_zero ha.ne' (gibbsKernel_pos c ε i j).ne') (hb j).ne',
    Real.log_mul ha.ne' (gibbsKernel_pos c ε i j).ne']
  simp only [gibbsKernel, Real.log_exp]
  field_simp
  ring

omit [Nonempty α] in
/-- An original positive Gibbs scaling minimizes the existing entropic objective over every
original feasible plan. -/
theorem gibbs_scaling_isMinOn (p : α → ℝ) (hp : ∀ i, 0 < p i)
    (q : β → ℝ) (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hπ : Transport.IsCoupling p q (plan (gibbsKernel c ε) p b)) :
    IsMinOn (Transport.entropicTransportCost c ε) {ρ | Transport.IsCoupling p q ρ}
      (plan (gibbsKernel c ε) p b) := by
  apply Transport.isMinOn_entropicTransportCost_of_potentials hπ _ hε.le
    (gibbs_log_potentials p hp c hε hb)
  intro i j
  exact mul_pos (mul_pos (rowScale_pos (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp
    (fun k ↦ (hb k).le) (sum_pos (fun k _ ↦ hb k) univ_nonempty) i)
    (gibbsKernel_pos c ε i j)) (hb j)

/-- Original positive equal-mass marginals and positive regularization derive positivity and
additive log potentials of the existing constructed entropic minimizer. -/
@[main_result, folklore]
theorem entropicCoupling_positive_potentials (p : α → ℝ) (hp : ∀ i, 0 < p i)
    (q : β → ℝ) (hq : ∀ j, 0 < q j) (hm : (∑ i, p i) = ∑ j, q j)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let hfeas := Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩
    let π := Transport.entropicCoupling hfeas c hε
    (∀ i j, 0 < π i j) ∧ ∃ (u : α → ℝ) (v : β → ℝ),
      ∀ i j, c i j + ε * Real.log (π i j) = u i + v j := by
  dsimp only
  obtain ⟨b, hb, hfix, hπ⟩ := exists_scaling (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp q hq hm
  have he : Transport.entropicCoupling
      (Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩) c hε =
      plan (gibbsKernel c ε) p b :=
    (Transport.strictConvexOn_entropicTransportCost p q c hε).eq_of_isMinOn
      (Transport.entropicCoupling_isMinOn _ c hε)
      (gibbs_scaling_isMinOn p hp q c hε hb.1 hπ)
      (Transport.entropicCoupling_isCoupling _ c hε) hπ
  rw [he]
  refine ⟨fun i j ↦ ?_, fun i ↦ ε * Real.log (rowScale (gibbsKernel c ε) p b i),
    fun j ↦ ε * Real.log (b j), gibbs_log_potentials p hp c hε hb.1⟩
  exact mul_pos (mul_pos (rowScale_pos (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp
    (fun k ↦ (hb.1 k).le) (sum_pos (fun k _ ↦ hb.1 k) univ_nonempty) i)
    (gibbsKernel_pos c ε i j)) (hb.1 j)

end OptimizationDynamics.Transport.Scaling
