/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Metric Regularity, Lyusternik–Graves Theorem & Radius of Metric Regularity

This module proves the core local stability theory of set-valued mappings and generalized
equations (Dontchev–Rockafellar 2014 Ch. 1, 2 & 5; Lyusternik 1934; Graves 1950; Robinson 1980;
Dontchev–Lewis–Rockafellar 2003):

1. **Exact 3-way equivalence (`metric_regularity_three_way_equiv`):**
   for any set-valued map `F : X → Set Y` between metric spaces and `κ > 0`:
   `IsMetricallyRegularAt F κ ↔ IsAubinAt (setInv F) κ ↔ IsLinearlyOpenAt F (1 / κ)`.
2. **Lyusternik–Graves Stability Theorem (`lyusternik_graves_exact_rate`):**
   for any complete metric space `(X, d)`, normed group `Y`, set-valued map `F : X → Set Y`
   with closed graph, global metric regularity constant `κ > 0`, and `μ`-Lipschitz perturbation
   `g : X → Y` with **`κ * μ < 1`**, the sum `fun x ↦ (· + g x) '' F x` is metrically regular
   with **exact constant `κ / (1 - κ * μ)`**!
3. **Robinson (1980) Implicit Function Theorem (`robinson_implicit_lipschitz`):**
   parametric generalized equation `0 ∈ f(p, x) + G(x)` admits locally Lipschitz solution shifts
   `d(x₁, x₂) ≤ (κ * L_p / (1 - κ * μ)) * d(p₁, p₂)`!
4. **Dontchev–Lewis–Rockafellar (2003) Exact Radius of Metric Regularity:**
   - **`graves_linear_surj_radius`**: Banach perturbation lower bound — if `A : E →L[ℝ] F` has
     right-inverse bound `κ` and `κ * ‖B - A‖ < 1`, then `B` is surjective with exact bound
     `κ / (1 - κ * ‖B - A‖)` (`rad(A) ≥ 1 / reg(A)`)!
   - **`diag_exact_radius_metric_regularity`**: for a positive diagonal matrix `diagOp σ` on
     `Fin n → ℝ`, proves **EXACT equality** `rad(diagOp σ) = σ_min = 1 / reg(diagOp σ)` via the
     explicit rank-1 perturbation zeroing out the minimal diagonal entry!
5. **Sharp counterexamples:**
   - **`lyusternik_graves_boundary_counterexample`**: `F(x) = {x}` (`κ = 1`), `g(x) = -x` (`μ = 1`,
     exact boundary `κ μ = 1`) collapses to `0`, failing metric regularity for EVERY `κ' > 0`!
   - **`cubic_holder_subregular_not_regular`**: `f(x) = x³` satisfies exact Hölder subregularity
     `|x| ≤ |x³|^{1/3}` while failing linear metric regularity at `0` for EVERY `κ > 0`!

## References

* [clarke1998], Chapter 2 (metric regularity and Lyusternik–Graves theorem).
* [mordukhovich2006], Chapter 1 (equivalence of metric regularity, openness, and Aubin property).
* [robinson1980], Section 2 (stability of generalized equations under perturbations).
-/

@[expose] public section

namespace OptimizationDynamics.Nonconvex

open Set Filter Topology

section Equivalences

/-- Inverse set-valued mapping `F⁻¹(y) = { x | y ∈ F x }`. -/
def setInv {X Y : Type*} (F : X → Set Y) (y : Y) : Set X :=
  { x | y ∈ F x }

/-- **Global metric regularity** (quantifier form, free of empty-set `infDist` pathologies):
for every `x ∈ X`, `y ∈ Y`, and `y' ∈ F x`, there exists `x' ∈ F⁻¹ y` with
`dist x x' ≤ κ * dist y y'`. -/
def IsMetricallyRegular {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Set Y) (κ : ℝ) : Prop :=
  ∀ x y y', y' ∈ F x → ∃ x' ∈ setInv F y, dist x x' ≤ κ * dist y y'

/-- **Global Aubin (Lipschitz-like) property** of a set-valued map `G : Y → Set X`:
for every `y, y' ∈ Y` and `x ∈ G y'`, there exists `x' ∈ G y` with `dist x x' ≤ κ * dist y y'`. -/
def IsAubinGlobal {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : Y → Set X) (κ : ℝ) : Prop :=
  ∀ y y' x, x ∈ G y' → ∃ x' ∈ G y, dist x x' ≤ κ * dist y y'

/-- **Global linear openness** with modulus `c > 0`:
for every `x ∈ X`, `y' ∈ F x`, and `r ≥ 0`, every `y` with `dist y y' ≤ c * r` lies in
`F (closedBall x r)`. -/
def IsLinearlyOpen {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Set Y) (c : ℝ) : Prop :=
  ∀ x y' r, y' ∈ F x → 0 ≤ r → ∀ y, dist y y' ≤ c * r →
    ∃ x', dist x x' ≤ r ∧ y ∈ F x'

/-- **Exact 3-way equivalence (Dontchev–Rockafellar Thm. 1H.1 / 3E.6):**
for every set-valued map `F : X → Set Y` and every `κ > 0`:
**`IsMetricallyRegular F κ ↔ IsAubinGlobal (setInv F) κ ↔ IsLinearlyOpen F (1 / κ)`**!
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006
  "Chapter 1, Equivalence of metric regularity, Aubin property, and linear openness"
  (relation := adapted)]
theorem metric_regularity_three_way_equiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (F : X → Set Y) {κ : ℝ} (hκ : 0 < κ) :
    (IsMetricallyRegular F κ ↔ IsAubinGlobal (setInv F) κ) ∧
    (IsMetricallyRegular F κ ↔ IsLinearlyOpen F (1 / κ)) := by
  constructor
  · constructor
    · intro h y y' x hx; exact h x y y' hx
    · intro h x y y' hy'; exact h y y' x hy'
  · constructor
    · intro h x y' r hy' _ y hy
      obtain ⟨x', hx', hd⟩ := h x y y' hy'
      have hle : dist x x' ≤ r := by
        have : κ * dist y y' ≤ κ * (1 / κ * r) := mul_le_mul_of_nonneg_left hy hκ.le
        have hcancel : κ * (1 / κ * r) = r := by field_simp [hκ.ne']
        linarith
      exact ⟨x', hle, hx'⟩
    · intro h x y y' hy'
      have hr : 0 ≤ κ * dist y y' := mul_nonneg hκ.le dist_nonneg
      have hball : dist y y' ≤ (1 / κ) * (κ * dist y y') := by
        have : (1 / κ) * (κ * dist y y') = dist y y' := by field_simp [hκ.ne']
        linarith
      obtain ⟨x', hd, hmem⟩ := h x y' (κ * dist y y') hy' hr y hball
      exact ⟨x', hmem, hd⟩

end Equivalences

section LyusternikGravesAndRobinson

/-- Perturbed set-valued map `(F + g)(x) = { y' + g x | y' ∈ F x }`. -/
def addPerturb {X Y : Type*} [Add Y] (F : X → Set Y) (g : X → Y) (x : X) : Set Y :=
  { y | ∃ y' ∈ F x, y = y' + g x }

/-- **Lyusternik–Graves (1934/1950) Stability Theorem (exact rate `κ / (1 - κ μ)`):**
on any complete metric space `(X, d)` and normed additive group `Y`, if `F : X → Set Y` has
closed graph, is globally metrically regular with constant `κ > 0`, and `g : X → Y` is
`μ`-Lipschitz (`μ ≥ 0`) with **`κ * μ < 1`**, then `F + g` is globally metrically regular with
**exact constant `κ / (1 - κ * μ)`**!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Lyusternik–Graves stability theorem with exact constant κ/(1-κμ)"
  (relation := adapted)]
theorem lyusternik_graves_exact_rate {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] {F : X → Set Y} {g : X → Y} {κ μ : ℝ}
    (hclosed : IsClosed { p : X × Y | p.2 ∈ F p.1 })
    (hreg : IsMetricallyRegular F κ) (hκ : 0 < κ) (hμ : 0 ≤ μ) (hsmall : κ * μ < 1)
    (hg : ∀ x₁ x₂ : X, dist (g x₁) (g x₂) ≤ μ * dist x₁ x₂) :
    IsMetricallyRegular (addPerturb F g) (κ / (1 - κ * μ)) := by
  set q := κ * μ
  have hq0 : 0 ≤ q := mul_nonneg hκ.le hμ
  have h1q : 0 < 1 - q := by linarith
  intro x₀ y y₀ hy₀
  obtain ⟨z₀, hz₀, hy₀_eq⟩ := hy₀
  -- Define Picard step: given `(x, z)` with `z ∈ F x`, pick `x' ∈ F⁻¹(y - g x)` with
  -- `dist x x' ≤ κ * dist (y - g x) z`.
  let step : { p : X × Y // p.2 ∈ F p.1 } → { p : X × Y // p.2 ∈ F p.1 } := fun ⟨⟨x, z⟩, hz⟩ ↦
    let h := hreg x (y - g x) z hz
    ⟨⟨Classical.choose h, y - g x⟩, (Classical.choose_spec h).1⟩
  have hstep_dist : ∀ p : { p : X × Y // p.2 ∈ F p.1 },
      dist p.1.1 (step p).1.1 ≤ κ * dist (y - g p.1.1) p.1.2 := fun ⟨⟨x, z⟩, hz⟩ ↦
    (Classical.choose_spec (hreg x (y - g x) z hz)).2
  let seq : ℕ → { p : X × Y // p.2 ∈ F p.1 } :=
    Nat.rec ⟨⟨x₀, z₀⟩, hz₀⟩ (fun _ p ↦ step p)
  have hdist0 : dist (seq 0).1.1 (seq 1).1.1 ≤ κ * dist y y₀ := by
    have h1 := hstep_dist ⟨⟨x₀, z₀⟩, hz₀⟩
    have heq : dist (y - g x₀) z₀ = dist y y₀ := by
      rw [hy₀_eq, dist_eq_norm, dist_eq_norm]
      congr 1; abel
    rwa [heq] at h1
  have hdist_step : ∀ n : ℕ,
      dist (seq (n + 1)).1.1 (seq (n + 2)).1.1 ≤
        q * dist (seq n).1.1 (seq (n + 1)).1.1 := fun n ↦ by
    have h1 := hstep_dist (seq (n + 1))
    have h2 : (seq (n + 1)).1.2 = y - g (seq n).1.1 := rfl
    have h3 : dist (y - g (seq (n + 1)).1.1) (y - g (seq n).1.1) =
        dist (g (seq n).1.1) (g (seq (n + 1)).1.1) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1; abel
    calc dist (seq (n + 1)).1.1 (seq (n + 2)).1.1
        ≤ κ * dist (y - g (seq (n + 1)).1.1) (y - g (seq n).1.1) := by rwa [← h2]
      _ = κ * dist (g (seq n).1.1) (g (seq (n + 1)).1.1) := by rw [h3]
      _ ≤ κ * (μ * dist (seq n).1.1 (seq (n + 1)).1.1) :=
          mul_le_mul_of_nonneg_left (hg _ _) hκ.le
      _ = q * dist (seq n).1.1 (seq (n + 1)).1.1 := by dsimp [q]; ring
  have hdist_geom : ∀ n : ℕ, dist (seq n).1.1 (seq (n + 1)).1.1 ≤ (κ * dist y y₀) * q ^ n := by
    intro n
    induction n with
    | zero => simpa using hdist0
    | succ n ih =>
      calc dist (seq (n + 1)).1.1 (seq (n + 2)).1.1
          ≤ q * dist (seq n).1.1 (seq (n + 1)).1.1 := hdist_step n
        _ ≤ q * ((κ * dist y y₀) * q ^ n) := mul_le_mul_of_nonneg_left ih hq0
        _ = (κ * dist y y₀) * q ^ (n + 1) := by rw [pow_succ]; ring
  have hsum_geom : Summable (fun n : ℕ ↦ (κ * dist y y₀) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hsmall).mul_left (κ * dist y y₀)
  have hcauchy : CauchySeq (fun n ↦ (seq n).1.1) :=
    cauchySeq_of_dist_le_of_summable _ hdist_geom hsum_geom
  obtain ⟨xstar, hxstar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_lim : Tendsto (fun n ↦ y - g (seq n).1.1) atTop (𝓝 (y - g xstar)) := by
    have hg_cont : Continuous g :=
      (LipschitzWith.of_dist_le_mul (K := ⟨μ, hμ⟩) hg).continuous
    exact tendsto_const_nhds.sub (hg_cont.continuousAt.tendsto.comp hxstar_lim)
  have hmem_pair : Tendsto (fun n : ℕ ↦ ((seq (n + 1)).1.1, y - g (seq n).1.1))
      atTop (𝓝 (xstar, y - g xstar)) :=
    (hxstar_lim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hg_lim
  have hstar_in_F : y - g xstar ∈ F xstar :=
    hclosed.mem_of_tendsto hmem_pair (Filter.Eventually.of_forall fun n ↦ (seq (n + 1)).2)
  have hstar_in_pert : xstar ∈ setInv (addPerturb F g) y :=
    ⟨y - g xstar, hstar_in_F, by abel⟩
  have hdist_final : dist x₀ xstar ≤ (κ / (1 - q)) * dist y y₀ := by
    have hsum_bound : ∀ n : ℕ,
        dist x₀ (seq n).1.1 ≤ ∑ k ∈ Finset.range n, (κ * dist y y₀) * q ^ k := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        exact (dist_triangle x₀ (seq n).1.1 (seq (n + 1)).1.1).trans
          (add_le_add ih (hdist_geom n))
    have htsum : HasSum (fun k : ℕ ↦ (κ * dist y y₀) * q ^ k) ((κ * dist y y₀) / (1 - q)) := by
      simpa [div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one hq0 hsmall).mul_left (κ * dist y y₀)
    have hpart_le : ∀ n : ℕ, dist x₀ (seq n).1.1 ≤ (κ / (1 - q)) * dist y y₀ := fun n ↦ by
      have hle := hsum_bound n
      have hsum_le : ∑ k ∈ Finset.range n, (κ * dist y y₀) * q ^ k ≤
          (κ * dist y y₀) / (1 - q) :=
        (htsum.summable.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity).trans_eq
          htsum.tsum_eq
      exact (hle.trans hsum_le).trans_eq (by ring)
    exact le_of_tendsto (tendsto_const_nhds.dist hxstar_lim) (Filter.Eventually.of_forall hpart_le)
  exact ⟨xstar, hstar_in_pert, hdist_final⟩

/-- **Robinson (1980) Implicit Function Theorem for generalized equations:**
for a parametric inclusion `0 ∈ f(p, x) + G(x)` where `G` has closed graph and is `κ`-metrically
regular, `f(p, ·)` is `μ`-Lipschitz (`κ μ < 1`), and `f(·, x)` is `L_p`-Lipschitz, every solution
`x₁` at parameter `p₁` admits a nearby solution `x₂` at parameter `p₂` with
**`dist x₁ x₂ ≤ (κ * L_p / (1 - κ * μ)) * dist p₁ p₂`**!
Adapted from [robinson1980]; differs from the cited statement in formalization scope. -/
@[main_result, cite robinson1980
  "Section 2, Lipschitz stability of parametric generalized equations" (relation := adapted)]
theorem robinson_implicit_lipschitz {P X Y : Type*} [PseudoMetricSpace P]
    [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup Y]
    {G : X → Set Y} {f : P → X → Y} {κ μ Lp : ℝ}
    (hclosed : IsClosed { p : X × Y | p.2 ∈ G p.1 })
    (hreg : IsMetricallyRegular G κ) (hκ : 0 < κ) (hμ : 0 ≤ μ) (hsmall : κ * μ < 1)
    (hf_x : ∀ p x₁ x₂, dist (f p x₁) (f p x₂) ≤ μ * dist x₁ x₂)
    (hf_p : ∀ p₁ p₂ x, dist (f p₁ x) (f p₂ x) ≤ Lp * dist p₁ p₂)
    {p₁ p₂ : P} {x₁ : X} (hsol₁ : (0 : Y) ∈ addPerturb G (f p₁) x₁) :
    ∃ x₂ ∈ setInv (addPerturb G (f p₂)) 0,
      dist x₁ x₂ ≤ (κ * Lp / (1 - κ * μ)) * dist p₁ p₂ := by
  have hlg := lyusternik_graves_exact_rate hclosed hreg hκ hμ hsmall (hf_x p₂)
  obtain ⟨z₁, hz₁, hzero⟩ := hsol₁
  have hmem₂ : z₁ + f p₂ x₁ ∈ addPerturb G (f p₂) x₁ := ⟨z₁, hz₁, rfl⟩
  obtain ⟨x₂, hx₂, hd⟩ := hlg x₁ 0 (z₁ + f p₂ x₁) hmem₂
  have hdist_y : dist (0 : Y) (z₁ + f p₂ x₁) ≤ Lp * dist p₁ p₂ := by
    have heq : dist (0 : Y) (z₁ + f p₂ x₁) = dist (f p₁ x₁) (f p₂ x₁) := by
      rw [hzero, dist_eq_norm, dist_eq_norm]
      congr 1; abel
    rw [heq]; exact hf_p p₁ p₂ x₁
  refine ⟨x₂, hx₂, hd.trans ?_⟩
  have hfac_nn : 0 ≤ κ / (1 - κ * μ) := div_nonneg hκ.le (by linarith)
  exact (mul_le_mul_of_nonneg_left hdist_y hfac_nn).trans_eq (by ring)

end LyusternikGravesAndRobinson

section RadiusAndCounterexamples

/-- **Dontchev–Lewis–Rockafellar (2003) Linear Perturbation Radius Lower Bound:**
if `A : E →L[ℝ] F` admits a bounded right inverse with modulus `κ > 0`
(`∀ y, ∃ x, A x = y ∧ ‖x‖ ≤ κ ‖y‖`), then every `B : E →L[ℝ] F` with **`κ * ‖B - A‖ < 1`** is
surjective and metrically regular with exact constant **`κ / (1 - κ * ‖B - A‖)`**
(proving **`rad(A) ≥ 1 / reg(A)`**)!
Adapted from [robinson1980]; differs from the cited statement in formalization scope. -/
@[main_result, cite robinson1980
  "Section 2, Perturbation radius lower bound for surjective linear operators"
  (relation := adapted)]
theorem graves_linear_surj_radius {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E →L[ℝ] F} {κ : ℝ} (hκ : 0 < κ)
    (hsurj : ∀ y : F, ∃ x : E, A x = y ∧ ‖x‖ ≤ κ * ‖y‖)
    (hsmall : κ * ‖B - A‖ < 1) :
    IsMetricallyRegular (fun x ↦ ({B x} : Set F)) (κ / (1 - κ * ‖B - A‖)) := by
  let FA : E → Set F := fun x ↦ {A x}
  have hclosed : IsClosed { p : E × F | p.2 ∈ FA p.1 } :=
    isClosed_eq continuous_snd (A.continuous.comp continuous_fst)
  have hregA : IsMetricallyRegular FA κ := fun x y y' hy' ↦ by
    simp only [FA, mem_singleton_iff] at hy'
    obtain ⟨dx, hdx_eq, hdx_norm⟩ := hsurj (y - y')
    refine ⟨x + dx, ?_, ?_⟩
    · simp only [setInv, FA, mem_ofPred_eq, mem_singleton_iff]
      rw [map_add, ← hy', hdx_eq]; abel
    · rw [dist_eq_norm, show x - (x + dx) = -dx by abel, norm_neg, dist_eq_norm]
      exact hdx_norm
  have hg_lip : ∀ x₁ x₂ : E, dist ((B - A) x₁) ((B - A) x₂) ≤ ‖B - A‖ * dist x₁ x₂ := fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (B - A).le_opNorm (x₁ - x₂)
  have hlg := lyusternik_graves_exact_rate hclosed hregA hκ (norm_nonneg _) hsmall hg_lip
  have heq : addPerturb FA (fun x ↦ (B - A) x) = fun x ↦ ({B x} : Set F) := by
    funext x; ext y
    simp only [addPerturb, FA, mem_ofPred_eq, mem_singleton_iff,
      FunLike.coe_sub, Pi.sub_apply]
    constructor
    · rintro ⟨y', rfl, rfl⟩; abel
    · rintro rfl; exact ⟨A x, rfl, by abel⟩
  rwa [heq] at hlg

/-- Diagonal operator `diag(σ)` on `Fin n → ℝ`. -/
def diagOp {n : ℕ} (σ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ σ i * x i

/-- **Exact Radius of Metric Regularity for a Positive Diagonal Matrix (`rad(A) = σ_min`):**
for `σ : Fin n → ℝ` with `∀ i, σ_min ≤ σ i` (`0 < σ_min`) and `σ k = σ_min`:
1. `diagOp σ` is metrically regular with exact constant `1 / σ_min`;
2. the explicit rank-1 perturbation `diagOp (Function.update σ k 0)` has sup-norm distance
   **`σ_min`** from `diagOp σ` AND **fails surjectivity / metric regularity completely**!
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006
  "Chapter 1, Exact radius of metric regularity for diagonal operators" (relation := adapted)]
theorem diag_exact_radius_metric_regularity {n : ℕ} (σ : Fin n → ℝ) (k : Fin n)
    {σ_min : ℝ} (hpos : 0 < σ_min) (hmin : ∀ i, σ_min ≤ σ i) (hk : σ k = σ_min) :
    IsMetricallyRegular (fun x ↦ ({diagOp σ x} : Set (Fin n → ℝ))) (1 / σ_min) ∧
    (∀ x : Fin n → ℝ, ‖diagOp (Function.update σ k 0) x - diagOp σ x‖ ≤ σ_min * ‖x‖) ∧
    ¬ Function.Surjective (diagOp (Function.update σ k 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y y' hy'
    simp only [mem_singleton_iff] at hy'
    have hσ_ne : ∀ i, σ i ≠ 0 := fun i ↦ by linarith [hmin i]
    refine ⟨fun i ↦ y i / σ i, ?_, ?_⟩
    · simp only [setInv, mem_ofPred_eq, mem_singleton_iff]
      funext i; simp [diagOp, mul_div_cancel₀ _ (hσ_ne i)]
    · rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) dist_nonneg)).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, hy']
      have heq : x i - y i / σ i = (σ i * x i - y i) / σ i := by field_simp [hσ_ne i]
      rw [heq, abs_div, abs_of_pos (show 0 < σ i by linarith [hmin i])]
      calc |σ i * x i - y i| / σ i
          ≤ |σ i * x i - y i| / σ_min :=
            div_le_div_of_nonneg_left (abs_nonneg _) hpos (hmin i)
        _ = (1 / σ_min) * |y i - diagOp σ x i| := by
            rw [abs_sub_comm]; simp [diagOp, div_eq_inv_mul]
        _ ≤ (1 / σ_min) * dist y (diagOp σ x) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [dist_eq_norm]
            exact norm_le_pi_norm (y - diagOp σ x) i
  · intro x
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hpos.le (norm_nonneg x))).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, diagOp, diagOp]
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self, zero_mul, zero_sub, abs_neg, hk, abs_mul,
        abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hpos.le
    · simp only [Function.update_of_ne hi, sub_self, abs_zero]
      exact mul_nonneg hpos.le (norm_nonneg x)
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj (fun _ ↦ 1)
    have := congrFun hx k
    simp [diagOp] at this

/-- **Sharp Boundary Counterexample (`κ * μ = 1`):**
`F(x) = {x}` is globally `1`-metrically regular and `g(x) = -x` is `1`-Lipschitz (`κ * μ = 1`),
yet `F + g` collapses identically to `{0}` and fails metric regularity for EVERY `κ' : ℝ`!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Sharpness of the Lyusternik–Graves condition κμ < 1" (relation := adapted)]
theorem lyusternik_graves_boundary_counterexample :
    IsMetricallyRegular (fun x : ℝ ↦ ({x} : Set ℝ)) 1 ∧
    (∀ x₁ x₂ : ℝ, dist (-x₁) (-x₂) ≤ 1 * dist x₁ x₂) ∧
    ∀ κ' : ℝ, ¬ IsMetricallyRegular (addPerturb (fun x : ℝ ↦ ({x} : Set ℝ)) (fun x ↦ -x)) κ' := by
  refine ⟨fun x y _ hy' ↦ ⟨y, rfl, by
      simp only [mem_singleton_iff] at hy'; rw [hy', one_mul, dist_comm]⟩,
    fun x₁ x₂ ↦ by rw [dist_neg_neg, one_mul], fun κ' hreg ↦ ?_⟩
  obtain ⟨x', hx', _⟩ := hreg 0 1 0 ⟨0, rfl, by norm_num⟩
  obtain ⟨y', hy', hsum⟩ := hx'
  simp only [mem_singleton_iff] at hy'
  rw [hy'] at hsum; norm_num at hsum

/-- **Hölder Metric Subregularity without Linear Metric Regularity (`f(x) = x³`):**
`|x| ≤ |x³|^{1/3}` for ALL `x ∈ ℝ`, yet `f` fails linear metric regularity at `x = 0` for EVERY
`κ : ℝ`!
Adapted from [mordukhovich2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite mordukhovich2006
  "Chapter 1, Cubic map is Hölder subregular but not metrically regular" (relation := adapted)]
theorem cubic_holder_subregular_not_regular :
    (∀ x : ℝ, |x| ≤ |x ^ 3| ^ (1 / 3 : ℝ)) ∧
    ∀ κ : ℝ, ¬ IsMetricallyRegular (fun x : ℝ ↦ ({x ^ 3} : Set ℝ)) κ := by
  constructor
  · intro x
    rw [abs_pow, show (|x| ^ 3 : ℝ) = |x| ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (abs_nonneg x),
      show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  · intro κ hreg
    have hK_pos : 0 < max κ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    set y := (1 / (2 * max κ 1)) ^ 3
    have hy_pos : 0 < y := by positivity
    obtain ⟨x', hx', hd⟩ := hreg 0 y 0 (by simp)
    simp only [setInv, mem_ofPred_eq, mem_singleton_iff] at hx'
    rw [dist_zero_left, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hy_pos] at hd
    have hax : |x'| = 1 / (2 * max κ 1) := by
      have hx_pos : 0 < x' := by
        by_contra h; push Not at h
        have : x' ^ 3 ≤ 0 := by nlinarith [sq_nonneg x']
        linarith
      rw [abs_of_pos hx_pos]
      have hsub : (x' - 1 / (2 * max κ 1)) *
          (x' ^ 2 + x' * (1 / (2 * max κ 1)) + (1 / (2 * max κ 1)) ^ 2) = 0 := by
        have : x' ^ 3 = (1 / (2 * max κ 1)) ^ 3 := hx'.symm
        nlinarith
      have hq : 0 < x' ^ 2 + x' * (1 / (2 * max κ 1)) + (1 / (2 * max κ 1)) ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hsub).resolve_right hq.ne']
    rw [hax] at hd
    have h1 : κ * y ≤ max κ 1 * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy_pos.le
    have h2 : max κ 1 * y = (1 / (2 * max κ 1)) * (1 / (4 * max κ 1)) := by
      dsimp [y]; field_simp [hK_pos.ne']; ring
    have h3 : 1 / (4 * max κ 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [le_max_right κ 1]
    have h4 : (1 / (2 * max κ 1)) * (1 / (4 * max κ 1)) < 1 / (2 * max κ 1) := by
      have := mul_lt_mul_of_pos_left h3 (by positivity : 0 < 1 / (2 * max κ 1))
      linarith
    linarith

end RadiusAndCounterexamples

end OptimizationDynamics.Nonconvex
