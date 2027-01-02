/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii
import OptimizationDynamics.PDE.Viscosity.GeneralCrandallIshii

/-!
# General Parabolic Crandall–Ishii Theorem & Comparison Principle (CIL §8, Theorems 8.2 & 8.3)

This module closes the **parabolic twin half of `depth_audit.md` Rank #1** by lifting
`GeneralCrandallIshii.crandall_ishii_general` from `Fin (n + 1) → ℝ` directly to
space-time `ℝ × (Fin n → ℝ)`, eliminating **both `hCI` and `C^{1,1}` (and semiconvexity, and
strict properness `γ > 0`!)** from `SecondOrderParabolic.parabolic_comparison_principle`:

1. **Space-time packing & parabolic jet embedding:**
   - `packTX t x := Fin.cons t x`, `spatialBlock H := H.submatrix Fin.succ Fin.succ`.
   - `memParaSuperjet2_of_spaceTime_superjet` / `memParaSubjet2_of_spaceTime_subjet`:
     shows the time-time and time-space quadratic terms `½ H₀₀ (s - t)² + (s - t) ⟨h, y - x⟩`
     are `o(|s - t| + ‖y - x‖²)` as `(s, y) → (t, x)`, lifting seamlessly to closures
     (`memParaSuperjet2Closure_of_spaceTime`, `memParaSubjet2Closure_of_spaceTime`).
2. **Parabolic Crandall–Ishii Theorem (`parabolic_crandall_ishii_general`, CIL Thm. 8.3):**
   - For arbitrary bounded u.s.c. `u` and bounded l.s.c. `v` on `ℝ × (Fin n → ℝ)`, given
     `α > 0`, `δ > 0`, and a global maximizer `(t₀, x₀, s₀, y₀)` of
     `u t x - v s y - (α / 2) * ((t - s)² + euclSq (x - y))`, yields `a := α * (t₀ - s₀)`,
     `p := α • (x₀ - y₀)`, and symmetric spatial matrices `X, Y` with:
     - `memParaSuperjet2Closure u t₀ x₀ a p X`,
     - `memParaSubjet2Closure v s₀ y₀ a p Y`,
     - exact spatial `2n × 2n` block PSD
       `fromBlocks X 0 0 (-Y) ⪯ fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1)`
       (`α' = α + 2 * δ * α ^ 2`),
     - `(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`,
     - `(Y - X).PosSemidef`.
3. **Unconditional Parabolic Comparison Principle
   (`parabolic_comparison_no_hCI_usc`, CIL Thm. 8.2):**
   - For **arbitrary bounded u.s.c. subsolutions `u` and bounded l.s.c. supersolutions `v`**
     of `u_t + F(t, x, u, Du, D²u) = 0` on `[0, T] × K` with **NO `hCI`, NO `C^{1,1}`,
     NO semiconvexity, and NO strict properness (`γ > 0`)**, proves `u t x ≤ v t x` for all
     `t ∈ Ico 0 T`, `x ∈ K` (and on all of `Icc 0 T ×ˢ K` in `parabolic_comparison_no_hCI`
     when `u - v` is continuous on `Icc 0 T ×ˢ K`).

## References

* [crandallishii1992], Section 8, Theorems 8.2 and 8.3.
* [evans2010], Chapter 10.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset
open scoped BigOperators

section SpaceTimeJets

variable {n : ℕ}

/-- Pack `(t, x) ∈ ℝ × (Fin n → ℝ)` into `Fin (n + 1) → ℝ`. -/
def packTX (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t x

/-- Extract the spatial `n × n` block `H_{i+1, j+1}` of an `(n + 1) × (n + 1)` matrix. -/
def spatialBlock (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H.submatrix Fin.succ Fin.succ

theorem packTX_sub (t s : ℝ) (x y : Fin n → ℝ) :
    packTX t x - packTX s y = packTX (t - s) (x - y) := by
  funext i; refine Fin.cases ?_ ?_ i <;> simp [packTX]

theorem euclSq_packTX (t : ℝ) (x : Fin n → ℝ) :
    euclSq (packTX t x) = t ^ 2 + euclSq x := by
  simp only [euclSq, dotProduct, packTX, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem dotProduct_packTX (a b : ℝ) (p q : Fin n → ℝ) :
    dotProduct (packTX a p) (packTX b q) = a * b + dotProduct p q := by
  simp only [dotProduct, packTX, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem continuous_packTX : Continuous fun z : ℝ × (Fin n → ℝ) ↦ packTX z.1 z.2 :=
  continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

theorem continuous_spatialBlock :
    Continuous (spatialBlock : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply j.succ).comp (continuous_apply i.succ)

theorem spatialBlock_isSymm {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hH : H.IsSymm) :
    (spatialBlock H).IsSymm := by
  ext i j
  simpa [spatialBlock, Matrix.transpose_apply] using congrFun (congrFun hH i.succ) j.succ

/-- Exact quadratic expansion of `quadForm H (packTX τ h)`. -/
private theorem quadForm_packTX {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : H.IsSymm) (τ : ℝ) (h : Fin n → ℝ) :
    quadForm H (packTX τ h) =
      H 0 0 * τ ^ 2 + 2 * τ * dotProduct (fun i : Fin n ↦ H 0 i.succ) h +
        quadForm (spatialBlock H) h := by
  simp only [quadForm, spatialBlock, dotProduct, mulVec, packTX, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Matrix.submatrix_apply, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  have hsym : ∀ i : Fin n, H i.succ 0 = H 0 i.succ := fun i ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hH 0) i.succ
  have hcross : ∑ i : Fin n, h i * (H i.succ 0 * τ) = ∑ i : Fin n, τ * (H 0 i.succ * h i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]; ring
  have hcross2 : ∑ i : Fin n, 2 * τ * (H 0 i.succ * h i) =
      ∑ i : Fin n, τ * (H 0 i.succ * h i) + ∑ i : Fin n, τ * (H 0 i.succ * h i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross, hcross2]; ring

/-- Elementary absorption: `½ H₀₀ τ² + τ ⟨c, h⟩ = o(|τ| + euclSq h)` as `(τ, h) → (0, 0)`. -/
private theorem time_quad_terms_littleO {c₀ : ℝ} {c : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (0, 0),
      |(1 / 2 : ℝ) * c₀ * z.1 ^ 2 + z.1 * dotProduct c z.2| ≤
        ε * (|z.1| + euclSq z.2) := by
  set C : ℝ := euclNorm c
  set ρ : ℝ := ε / (|c₀| + C ^ 2 / (2 * ε) + 1)
  have hρ : 0 < ρ := by positivity
  have ht_ev : ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (0, 0), |z.1| < ρ := by
    have hcont : Tendsto (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) (𝓝 (0, 0)) (𝓝 0) :=
      continuous_fst.tendsto (0, 0)
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ)] with z hz
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  filter_upwards [ht_ev] with z hz
  have hcs : |dotProduct c z.2| ≤ C * euclNorm z.2 := abs_dotProduct_le_euclNorm c z.2
  have hcross : |z.1 * dotProduct c z.2| ≤
      (C ^ 2 / (2 * ε)) * z.1 ^ 2 + (ε / 2) * euclSq z.2 := by
    have h1 : |z.1 * dotProduct c z.2| ≤ |z.1| * C * euclNorm z.2 := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have ham : 0 ≤ (C * |z.1| - ε * euclNorm z.2) ^ 2 := sq_nonneg _
    have hsq : |z.1| ^ 2 = z.1 ^ 2 := sq_abs z.1
    rw [← euclNorm_sq]
    have h2 : |z.1| * C * euclNorm z.2 ≤
        (C ^ 2 / (2 * ε)) * z.1 ^ 2 + (ε / 2) * euclNorm z.2 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (by nlinarith [ham, hsq] : 2 * ε * (|z.1| * C * euclNorm z.2) ≤
          C ^ 2 * z.1 ^ 2 + ε ^ 2 * euclNorm z.2 ^ 2)
        (by positivity : 0 ≤ 1 / (2 * ε))
      have hl : 1 / (2 * ε) * (2 * ε * (|z.1| * C * euclNorm z.2)) =
          |z.1| * C * euclNorm z.2 := by field_simp [hε.ne']
      have hr : 1 / (2 * ε) * (C ^ 2 * z.1 ^ 2 + ε ^ 2 * euclNorm z.2 ^ 2) =
          (C ^ 2 / (2 * ε)) * z.1 ^ 2 + (ε / 2) * euclNorm z.2 ^ 2 := by
        field_simp [hε.ne']
      linarith
    exact h1.trans h2
  have ht2 : |(1 / 2 : ℝ) * c₀ * z.1 ^ 2| ≤ |c₀| * z.1 ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg z.1)]
    nlinarith [abs_nonneg c₀, sq_nonneg z.1]
  have hcoef_t : (|c₀| + C ^ 2 / (2 * ε)) * |z.1| ≤ ε := by
    have h1 : (|c₀| + C ^ 2 / (2 * ε)) * |z.1| ≤ (|c₀| + C ^ 2 / (2 * ε) + 1) * ρ := by
      have : 0 ≤ |c₀| + C ^ 2 / (2 * ε) := by positivity
      nlinarith
    have h2 : (|c₀| + C ^ 2 / (2 * ε) + 1) * ρ = ε := by
      dsimp [ρ]; field_simp [show |c₀| + C ^ 2 / (2 * ε) + 1 ≠ 0 by positivity]
    linarith
  have hsq_abs : (|c₀| + C ^ 2 / (2 * ε)) * z.1 ^ 2 ≤ ε * |z.1| := by
    have h1 : z.1 ^ 2 = |z.1| * |z.1| := by rw [← sq, sq_abs]
    rw [h1]; nlinarith [abs_nonneg z.1]
  have htri := abs_add_le ((1 / 2 : ℝ) * c₀ * z.1 ^ 2) (z.1 * dotProduct c z.2)
  nlinarith [euclSq_nonneg z.2]

/-- A space-time elliptic superjet on `Fin (n + 1) → ℝ` yields a parabolic superjet! -/
theorem memParaSuperjet2_of_spaceTime_superjet {u : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} {a : ℝ} {p : Fin n → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hjet : memSuperjet2 (fun z : Fin (n + 1) → ℝ ↦ u (z 0) (Fin.tail z))
      (packTX t x) (packTX a p) H) :
    memParaSuperjet2 u t x a p (spatialBlock H) := by
  refine ⟨spatialBlock_isSymm hjet.1, fun ε hε ↦ ?_⟩
  have hsh : Tendsto (fun z : ℝ × (Fin n → ℝ) ↦ (z.1 - t, z.2 - x)) (𝓝 (t, x)) (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun z : ℝ × (Fin n → ℝ) ↦ z.1 - t) (𝓝 (t, x)) (𝓝 (t - t)) :=
      (continuous_fst.tendsto (t, x)).sub tendsto_const_nhds
    have h2 : Tendsto (fun z : ℝ × (Fin n → ℝ) ↦ z.2 - x) (𝓝 (t, x)) (𝓝 (x - x)) :=
      (continuous_snd.tendsto (t, x)).sub tendsto_const_nhds
    rw [sub_self] at h1 h2; exact h1.prodMk_nhds h2
  filter_upwards [(continuous_packTX.tendsto (t, x)).eventually (hjet.2 (ε / 2) (by linarith)),
    hsh.eventually (time_quad_terms_littleO (c₀ := H 0 0 + ε)
      (c := fun i ↦ H 0 i.succ) (by linarith : 0 < ε / 2))] with z hz hq
  dsimp only [packTX] at hz
  rw [show Fin.cons z.1 z.2 - Fin.cons t x = packTX (z.1 - t) (z.2 - x) from packTX_sub _ _ _ _,
    show dotProduct (Fin.cons a p) (packTX (z.1 - t) (z.2 - x)) =
      a * (z.1 - t) + dotProduct p (z.2 - x) from dotProduct_packTX _ _ _ _,
    quadForm_packTX hjet.1, euclSq_packTX] at hz
  have htail : Fin.tail (Fin.cons (α := fun _ ↦ ℝ) z.1 z.2) = z.2 := by
    funext i; simp [Fin.tail]
  have htail0 : Fin.tail (Fin.cons (α := fun _ ↦ ℝ) t x) = x := by
    funext i; simp [Fin.tail]
  rw [Fin.cons_zero, Fin.cons_zero, htail, htail0] at hz
  have hq_le := (le_abs_self _).trans hq
  nlinarith [hz, hq_le, abs_nonneg (z.1 - t), euclSq_nonneg (z.2 - x)]

/-- A space-time elliptic subjet on `Fin (n + 1) → ℝ` yields a parabolic subjet! -/
theorem memParaSubjet2_of_spaceTime_subjet {v : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} {a : ℝ} {p : Fin n → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hjet : memSubjet2 (fun z : Fin (n + 1) → ℝ ↦ v (z 0) (Fin.tail z))
      (packTX t x) (packTX a p) H) :
    memParaSubjet2 v t x a p (spatialBlock H) := by
  have hneg : memSuperjet2 (fun z : Fin (n + 1) → ℝ ↦ -v (z 0) (Fin.tail z))
      (packTX t x) (packTX (-a) (-p)) (-H) := by
    refine ⟨hjet.1.neg, fun ε hε ↦ (hjet.2 ε hε).mono fun z hz ↦ ?_⟩
    have hp : packTX (-a) (-p) = -packTX a p := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [packTX]
    rw [hp, neg_dotProduct, show quadForm (-H) (z - packTX t x) = -quadForm H (z - packTX t x) by
      simp [quadForm, Matrix.neg_mulVec, dotProduct_neg]]
    linarith
  have hpara := memParaSuperjet2_of_spaceTime_superjet (u := fun s y ↦ -v s y) hneg
  refine ⟨spatialBlock_isSymm hjet.1,
    fun ε hε ↦ (hpara.2 ε hε).mono fun z hz ↦ ?_⟩
  have hblk : spatialBlock (-H) = -spatialBlock H := rfl
  rw [hblk, show quadForm (-spatialBlock H) (z.2 - x) = -quadForm (spatialBlock H) (z.2 - x) by
    simp [quadForm, Matrix.neg_mulVec, dotProduct_neg], neg_dotProduct] at hz
  linarith

/-- Lifting a space-time elliptic superjet closure to a parabolic superjet closure. -/
theorem memParaSuperjet2Closure_of_spaceTime {u : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} {a : ℝ} {p : Fin n → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcl : memSuperjet2Closure (fun z : Fin (n + 1) → ℝ ↦ u (z 0) (Fin.tail z))
      (packTX t x) (packTX a p) H) :
    memParaSuperjet2Closure u t x a p (spatialBlock H) := by
  obtain ⟨zs, ps, Hs, hJ, hz_l, hu_l, hp_l, hH_l⟩ := hcl
  have hct : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply i.succ
  refine ⟨fun k ↦ zs k 0, fun k ↦ Fin.tail (zs k), fun k ↦ ps k 0, fun k ↦ Fin.tail (ps k),
    fun k ↦ spatialBlock (Hs k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hzk : packTX (zs k 0) (Fin.tail (zs k)) = zs k := Fin.cons_self_tail _
    have hpk : packTX (ps k 0) (Fin.tail (ps k)) = ps k := Fin.cons_self_tail _
    have hJk : memSuperjet2 (fun z : Fin (n + 1) → ℝ ↦ u (z 0) (Fin.tail z))
        (packTX (zs k 0) (Fin.tail (zs k))) (packTX (ps k 0) (Fin.tail (ps k))) (Hs k) := by
      rw [hzk, hpk]; exact hJ k
    exact memParaSuperjet2_of_spaceTime_superjet hJk
  · have h := (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.comp hz_l
    rw [show packTX t x 0 = t from rfl] at h; exact h
  · have h := hct.continuousAt.tendsto.comp hz_l
    rw [show Fin.tail (packTX t x) = x by funext i; simp [packTX, Fin.tail]] at h; exact h
  · simpa [packTX, Fin.tail_cons] using hu_l
  · have h := (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.comp hp_l
    rw [show packTX a p 0 = a from rfl] at h; exact h
  · have h := hct.continuousAt.tendsto.comp hp_l
    rw [show Fin.tail (packTX a p) = p by funext i; simp [packTX, Fin.tail]] at h; exact h
  · exact continuous_spatialBlock.continuousAt.tendsto.comp hH_l

/-- Lifting a space-time elliptic subjet closure to a parabolic subjet closure. -/
theorem memParaSubjet2Closure_of_spaceTime {v : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} {a : ℝ} {p : Fin n → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcl : memSubjet2Closure (fun z : Fin (n + 1) → ℝ ↦ v (z 0) (Fin.tail z))
      (packTX t x) (packTX a p) H) :
    memParaSubjet2Closure v t x a p (spatialBlock H) := by
  obtain ⟨zs, ps, Hs, hJ, hz_l, hv_l, hp_l, hH_l⟩ := hcl
  have hct : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply i.succ
  refine ⟨fun k ↦ zs k 0, fun k ↦ Fin.tail (zs k), fun k ↦ ps k 0, fun k ↦ Fin.tail (ps k),
    fun k ↦ spatialBlock (Hs k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hzk : packTX (zs k 0) (Fin.tail (zs k)) = zs k := Fin.cons_self_tail _
    have hpk : packTX (ps k 0) (Fin.tail (ps k)) = ps k := Fin.cons_self_tail _
    have hJk : memSubjet2 (fun z : Fin (n + 1) → ℝ ↦ v (z 0) (Fin.tail z))
        (packTX (zs k 0) (Fin.tail (zs k))) (packTX (ps k 0) (Fin.tail (ps k))) (Hs k) := by
      rw [hzk, hpk]; exact hJ k
    exact memParaSubjet2_of_spaceTime_subjet hJk
  · have h := (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.comp hz_l
    rw [show packTX t x 0 = t from rfl] at h; exact h
  · have h := hct.continuousAt.tendsto.comp hz_l
    rw [show Fin.tail (packTX t x) = x by funext i; simp [packTX, Fin.tail]] at h; exact h
  · simpa [packTX, Fin.tail_cons] using hv_l
  · have h := (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.comp hp_l
    rw [show packTX a p 0 = a from rfl] at h; exact h
  · have h := hct.continuousAt.tendsto.comp hp_l
    rw [show Fin.tail (packTX a p) = p by funext i; simp [packTX, Fin.tail]] at h; exact h
  · exact continuous_spatialBlock.continuousAt.tendsto.comp hH_l

end SpaceTimeJets

section ParabolicCrandallIshii

variable {n : ℕ}

private theorem spatialBlock_psd {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hH : H.PosSemidef) :
    (spatialBlock H).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨spatialBlock_isSymm hH.isHermitian, fun d ↦ ?_⟩
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 (packTX 0 d)
  rw [star_trivial] at h ⊢
  have heq : dotProduct (packTX 0 d) (H.mulVec (packTX 0 d)) =
      dotProduct d ((spatialBlock H).mulVec d) := by
    have hq := quadForm_packTX hH.isHermitian 0 d
    simpa [quadForm] using hq
  linarith

/-- **Parabolic Crandall–Ishii Theorem (Crandall–Ishii–Lions 1992, Theorem 8.3):**
for **arbitrary bounded u.s.c. `u` and bounded l.s.c. `v`** on `ℝ × (Fin n → ℝ)`
(**zero `C^{1,1}`, zero semiconvexity, zero `hCI`!**), if `(t₀, x₀, s₀, y₀)` globally maximizes
`u t x - v s y - (α / 2) * ((t - s)² + euclSq (x - y))` (`α > 0`), then for **every `δ > 0`**,
setting `a := α * (t₀ - s₀)`, `p := α • (x₀ - y₀)`, and `α' := α + 2 * δ * α ^ 2`, there exist
symmetric spatial matrices `X, Y : Matrix (Fin n) (Fin n) ℝ` such that:
1. **`memParaSuperjet2Closure u t₀ x₀ a p X`**,
2. **`memParaSubjet2Closure v s₀ y₀ a p Y`**,
3. **`(fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1) -
     fromBlocks X 0 0 (-Y)).PosSemidef`**,
4. **`(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`**,
5. **`(Y - X).PosSemidef`**.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 8.3, Parabolic Crandall–Ishii lemma for bounded u.s.c./l.s.c. functions"
  (relation := adapted)]
theorem parabolic_crandall_ishii_general {M α δ : ℝ}
    {u v : ℝ → (Fin n → ℝ) → ℝ} {t₀ s₀ : ℝ} {x₀ y₀ : Fin n → ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hδ : 0 < δ)
    (hu_bd : ∀ t x, |u t x| ≤ M) (hv_bd : ∀ s y, |v s y| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hmax : ∀ t s x y,
      u t x - v s y - (α / 2) * ((t - s) ^ 2 + euclSq (x - y)) ≤
        u t₀ x₀ - v s₀ y₀ - (α / 2) * ((t₀ - s₀) ^ 2 + euclSq (x₀ - y₀))) :
    let a := α * (t₀ - s₀)
    let p := α • (x₀ - y₀)
    let α' := α + 2 * δ * α ^ 2
    ∃ (X Y : Matrix (Fin n) (Fin n) ℝ),
      memParaSuperjet2Closure u t₀ x₀ a p X ∧
      memParaSubjet2Closure v s₀ y₀ a p Y ∧
      (Matrix.fromBlocks (α' • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α' • 1))
          (-(α' • 1)) (α' • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (X + (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      ((1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).PosSemidef ∧
      (Y - X).PosSemidef := by
  intro a p α'
  let U : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ u (z 0) (Fin.tail z)
  let V : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ v (z 0) (Fin.tail z)
  have hpack_c : Continuous (fun z : Fin (n + 1) → ℝ ↦ (z 0, Fin.tail z)) :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  have hmaxUV : ∀ z w : Fin (n + 1) → ℝ,
      U z - V w - (α / 2) * euclSq (z - w) ≤
        U (packTX t₀ x₀) - V (packTX s₀ y₀) - (α / 2) * euclSq (packTX t₀ x₀ - packTX s₀ y₀) := by
    intro z w
    have hzw : euclSq (z - w) = (z 0 - w 0) ^ 2 + euclSq (Fin.tail z - Fin.tail w) := by
      rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail w]
      change euclSq (packTX (z 0) (Fin.tail z) - packTX (w 0) (Fin.tail w)) = _
      rw [packTX_sub, euclSq_packTX]; simp only [Fin.cons_zero, Fin.tail_cons]
    have h0 : euclSq (packTX t₀ x₀ - packTX s₀ y₀) = (t₀ - s₀) ^ 2 + euclSq (x₀ - y₀) := by
      rw [packTX_sub, euclSq_packTX]
    rw [hzw, h0]
    simpa [U, V, packTX, Fin.tail_cons] using hmax (z 0) (w 0) (Fin.tail z) (Fin.tail w)
  obtain ⟨H₁, H₂, hU, hV, hblk, hH₁_lb, hH₂_ub, hH₁₂⟩ :=
    crandall_ishii_general (M := M) (α := α) (δ := δ)
      hM hα hδ (fun z ↦ hu_bd (z 0) (Fin.tail z)) (fun w ↦ hv_bd (w 0) (Fin.tail w))
      (hu_usc.comp hpack_c) (hv_lsc.comp hpack_c) hmaxUV
  have hp_eq : α • (packTX t₀ x₀ - packTX s₀ y₀) = packTX a p := by
    rw [packTX_sub]; funext i; refine Fin.cases ?_ ?_ i <;> simp [packTX, a, p]
  rw [hp_eq] at hU hV
  set X := spatialBlock H₁; set Y := spatialBlock H₂
  have hX_symm : X.IsSymm := (memParaSuperjet2Closure_of_spaceTime hU).elim fun _ h ↦ by
    obtain ⟨_, _, _, _, hJ, _, _, _, _, _, hX_l⟩ := h
    exact (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hX_l (Filter.Eventually.of_forall fun k ↦ (hJ k).1)
  have hY_symm : Y.IsSymm := (memParaSubjet2Closure_of_spaceTime hV).elim fun _ h ↦ by
    obtain ⟨_, _, _, _, hJ, _, _, _, _, _, hY_l⟩ := h
    exact (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hY_l (Filter.Eventually.of_forall fun k ↦ (hJ k).1)
  have hblk_sp : (Matrix.fromBlocks (α' • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α' • 1))
      (-(α' • 1)) (α' • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun s ↦ ?_⟩
    · refine Matrix.IsSymm.sub ?_ ?_
      · ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
      · ext (i | i) (j | j)
        · exact congrFun (congrFun hX_symm i) j
        · simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply]
        · exact congrArg Neg.neg (congrFun (congrFun hY_symm i) j)
    · let d₁ : Fin n → ℝ := fun i ↦ s (Sum.inl i)
      let d₂ : Fin n → ℝ := fun i ↦ s (Sum.inr i)
      have hs_eq : s = Sum.elim d₁ d₂ := by funext i; cases i <;> rfl
      have htest := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2
        (Sum.elim (packTX 0 d₁) (packTX 0 d₂))
      have hbeval : ∀ {m : ℕ} (P Q R S : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
          dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
          dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
            dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S a b ↦ by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          mul_add, Finset.sum_add_distrib]; ring
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval] at htest
      have hH1_sp : dotProduct (packTX 0 d₁) (H₁.mulVec (packTX 0 d₁)) =
          dotProduct d₁ (X.mulVec d₁) := by
        simpa [quadForm, X] using quadForm_packTX (by
          obtain ⟨_, _, Hs, hJ, _, _, _, hH_l⟩ := hU
          exact (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
            hH_l (Filter.Eventually.of_forall fun k ↦ (hJ k).1)) 0 d₁
      have hH2_sp : dotProduct (packTX 0 d₂) (H₂.mulVec (packTX 0 d₂)) =
          dotProduct d₂ (Y.mulVec d₂) := by
        simpa [quadForm, Y] using quadForm_packTX (by
          obtain ⟨_, _, Hs, hJ, _, _, _, hH_l⟩ := hV
          exact (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
            hH_l (Filter.Eventually.of_forall fun k ↦ (hJ k).1)) 0 d₂
      simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul, hH1_sp, hH2_sp,
        dotProduct_packTX, mul_zero, zero_add] at htest
      rw [hs_eq, star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval]
      simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul]
      linarith
  have hX_lb : (X + (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have heq : spatialBlock (H₁ + (1 / δ + 2 * α) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
        X + (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [spatialBlock, X, Matrix.one_apply, Fin.succ_inj]
    rw [← heq]; exact spatialBlock_psd hH₁_lb
  have hY_ub : ((1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).PosSemidef := by
    have heq : spatialBlock ((1 / δ + 2 * α) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - H₂) =
        (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y := by
      ext i j; simp [spatialBlock, Y, Matrix.one_apply, Fin.succ_inj]
    rw [← heq]; exact spatialBlock_psd hH₂_ub
  have hYX : (Y - X).PosSemidef := spatialBlock_psd hH₁₂
  exact ⟨X, Y, memParaSuperjet2Closure_of_spaceTime hU, memParaSubjet2Closure_of_spaceTime hV,
    hblk_sp, hX_lb, hY_ub, hYX⟩

/-- **Unconditional Parabolic Comparison Principle (Crandall–Ishii–Lions 1992, Theorem 8.2):**
NO `hCI`, NO `C^{1,1}`, NO semiconvexity, and NO strict properness (`γ > 0`)!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 8.2, Unconditional parabolic comparison principle for u.s.c./l.s.c. solutions"
  (relation := adapted)]
theorem parabolic_comparison_no_hCI_usc
    {F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {M : ℝ} {ω : ℝ → ℝ}
    (hProp : ∀ t, IsProper (F t))
    (hF_cont : Continuous fun p : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hω_cont : ContinuousAt ω 0) (hω_zero : ω 0 = 0)
    (hStruct : ∀ (α : ℝ) (t s : ℝ) (x y : Fin n → ℝ) (r : ℝ)
      (X Y : Matrix (Fin n) (Fin n) ℝ),
      0 < α →
      (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-((2 * α) • 1))
          (-((2 * α) • 1)) ((2 * α) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef →
      F s y r (α • (x - y)) Y - F t x r (α • (x - y)) X ≤
        ω (α * ((t - s) ^ 2 + euclSq (x - y)) + |t - s| + euclNorm (x - y)))
    {T : ℝ} (hT : 0 < T) {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution F T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution F T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  classical
  intro t₀ ht₀ x₀ hx₀
  have hbar : ∀ δ > 0, u t₀ x₀ - δ / (T - t₀) ≤ v t₀ x₀ := by
    intro δ hδ
    let uδ : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦ u s y - δ / (T - s)
    set M_uv : ℝ := 2 * M + 1
    have hM_uv_pos : 0 < M_uv := by positivity
    set η : ℝ := min ((T - t₀) / 2) (δ / M_uv)
    have hη_pos : 0 < η := lt_min (by linarith [ht₀.2]) (div_pos hδ hM_uv_pos)
    set T' : ℝ := T - η
    have ht₀_le : t₀ ≤ T' := by
      have := min_le_left ((T - t₀) / 2) (δ / M_uv); dsimp [T']; linarith
    have hT'_lt : T' < T := by dsimp [T']; linarith
    have hT'_nn : 0 ≤ T' := ht₀.1.trans ht₀_le
    have hneg_T' : ∀ y ∈ K, uδ T' y - v T' y ≤ -1 := fun y hy ↦ by
      have h1 : u T' y - v T' y ≤ 2 * M := by
        linarith [(abs_le.mp (hu_bd T' ⟨hT'_nn, hT'_lt.le⟩ y hy)).2,
          (abs_le.mp (hv_bd T' ⟨hT'_nn, hT'_lt.le⟩ y hy)).1]
      have h2 : M_uv ≤ δ / (T - T') := by
        have hle : T - T' ≤ δ / M_uv := by
          dsimp [T']; linarith [min_le_right ((T - t₀) / 2) (δ / M_uv)]
        rw [le_div_iff₀ (sub_pos.mpr hT'_lt)]
        exact (le_div_iff₀' hM_uv_pos).mp hle
      dsimp [uδ, M_uv] at h2 ⊢; linarith
    set D : Set (ℝ × (Fin n → ℝ)) := Icc 0 T' ×ˢ K
    have hD_comp : IsCompact D := isCompact_Icc.prod hK
    set Mδ : ℝ := M + δ / (T - T')
    set M' : ℝ := Mδ + 1
    let uE : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦ if (s, y) ∈ D then uδ s y else -M'
    let vE : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦ if (s, y) ∈ D then v s y else M'
    have huδ_bd : ∀ s ∈ Icc 0 T', ∀ y ∈ K, |uδ s y| ≤ Mδ := fun s hs y hy ↦ by
      have h1 : δ / (T - s) ≤ δ / (T - T') :=
        div_le_div_of_nonneg_left hδ.le (sub_pos.mpr hT'_lt) (by linarith [hs.2])
      have h2 : 0 ≤ δ / (T - s) := div_nonneg hδ.le (by linarith [hs.2, hT'_lt])
      have h3 := abs_le.mp (hu_bd s ⟨hs.1, hs.2.trans hT'_lt.le⟩ y hy)
      rw [abs_le]; dsimp [uδ, Mδ]; constructor <;> linarith
    have huE_bd : ∀ s y, |uE s y| ≤ M' := fun s y ↦ by
      dsimp [uE]; split_ifs with h
      · exact (huδ_bd s h.1 y h.2).trans (by dsimp [M']; linarith)
      · rw [abs_neg, abs_of_pos (by dsimp [M', Mδ]; positivity)]
    have hvE_bd : ∀ s y, |vE s y| ≤ M' := fun s y ↦ by
      dsimp [vE]; split_ifs with h
      · exact (hv_bd s ⟨h.1.1, h.1.2.trans hT'_lt.le⟩ y h.2).trans
          (by dsimp [M', Mδ]; linarith [div_nonneg hδ.le (sub_pos.mpr hT'_lt).le])
      · rw [abs_of_pos (by dsimp [M', Mδ]; positivity)]
    have huδ_usc : ∀ z ∈ D, ∀ r, uδ z.1 z.2 < r →
        ∀ᶠ w : ℝ × (Fin n → ℝ) in 𝓝 z, uδ w.1 w.2 < r := by
      intro z hz r hlt
      have hc : ContinuousAt (fun w : ℝ × (Fin n → ℝ) ↦ -(δ / (T - w.1))) z :=
        ((continuousAt_const.div (continuousAt_const.sub continuousAt_fst)
          (sub_ne_zero.mpr (by dsimp; linarith [hz.1.2, hT'_lt]))).neg)
      set η' := (r - uδ z.1 z.2) / 3
      have hη' : 0 < η' := by dsimp [η']; linarith
      have hu_lt : u z.1 z.2 < u z.1 z.2 + η' := by linarith
      have hc_lt : -(δ / (T - z.1)) < -(δ / (T - z.1)) + η' := by linarith
      filter_upwards [hu_usc z (u z.1 z.2 + η') hu_lt,
        hc.tendsto.eventually (Iio_mem_nhds hc_lt)] with w hw1 hw2
      have hη'_eq : 3 * η' = r - uδ z.1 z.2 := by dsimp [η']; ring
      dsimp [uδ] at hw2 hη'_eq ⊢; linarith [hw1, hw2, hη'_eq]
    have huE_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ uE z.1 z.2 := fun z r hlt ↦ by
      by_cases hz : z ∈ D
      · filter_upwards [huδ_usc z hz r (by simpa [uE, hz] using hlt)] with w hw
        dsimp [uE]; split_ifs with hwd
        · exact hw
        · have h1 : -M' < uδ z.1 z.2 := by
            dsimp [M']; linarith [(abs_le.mp (huδ_bd z.1 hz.1 z.2 hz.2)).1]
          have h2 : uδ z.1 z.2 < r := by simpa [uE, hz] using hlt
          linarith
      · filter_upwards [hD_comp.isClosed.isOpen_compl.mem_nhds hz] with w hw
        have : uE w.1 w.2 = -M' := ite_eq_right hw
        rw [this]; simpa [uE, hz] using hlt
    have hvE_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ vE z.1 z.2 := fun z r hlt ↦ by
      by_cases hz : z ∈ D
      · filter_upwards [hv_lsc z r (by simpa [vE, hz] using hlt)] with w hw
        dsimp [vE]; split_ifs with hwd
        · exact hw
        · have h1 : v z.1 z.2 < M' := by
            dsimp [M', Mδ]
            linarith [(abs_le.mp (hv_bd z.1 ⟨hz.1.1, hz.1.2.trans hT'_lt.le⟩ z.2 hz.2)).2,
              div_nonneg hδ.le (sub_pos.mpr hT'_lt).le]
          have h2 : r < v z.1 z.2 := by simpa [vE, hz] using hlt
          linarith
      · filter_upwards [hD_comp.isClosed.isOpen_compl.mem_nhds hz] with w hw
        have : vE w.1 w.2 = M' := ite_eq_right hw
        rw [this]; simpa [vE, hz] using hlt
    by_contra hbad; push Not at hbad
    have hsup_pos : 0 < uδ t₀ x₀ - v t₀ x₀ := by dsimp [uδ]; linarith
    have hz₀_D : (t₀, x₀) ∈ D := ⟨⟨ht₀.1, ht₀_le⟩, hx₀⟩
    have hdoub : ∀ k : ℕ,
        let α : ℝ := (k : ℝ) + 1
        ∃ (tk sk : ℝ) (xk yk : Fin n → ℝ),
          (tk, xk) ∈ D ∧ (sk, yk) ∈ D ∧
          uδ t₀ x₀ - v t₀ x₀ ≤ uδ tk xk - v sk yk -
            (α / 2) * ((tk - sk) ^ 2 + euclSq (xk - yk)) ∧
          (∀ t s x y,
            uE t x - vE s y - (α / 2) * ((t - s) ^ 2 + euclSq (x - y)) ≤
              uE tk xk - vE sk yk - (α / 2) * ((tk - sk) ^ 2 + euclSq (xk - yk))) := by
      intro k α
      let ψ : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) → ℝ := fun q ↦
        uδ q.1.1 q.1.2 - v q.2.1 q.2.2 - (α / 2) * ((q.1.1 - q.2.1) ^ 2 + euclSq (q.1.2 - q.2.2))
      have hψ_usc : UpperSemicontinuousOn ψ (D ×ˢ D) := fun q hq r hlt ↦ by
        let penFn : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) → ℝ := fun w ↦
          -(δ / (T - w.1.1)) - (α / 2) * ((w.1.1 - w.2.1) ^ 2 + euclSq (w.1.2 - w.2.2))
        have hc : ContinuousAt penFn q := by
          have h1 : ContinuousAt (fun w : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
              -(δ / (T - w.1.1))) q :=
            (continuousAt_const.div
              (continuousAt_const.sub (continuous_fst.comp continuous_fst).continuousAt)
              (sub_ne_zero.mpr (by dsimp; linarith [hq.1.1.2, hT'_lt]))).neg
          have h2 : Continuous (fun w : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
              -(α / 2) * ((w.1.1 - w.2.1) ^ 2 + euclSq (w.1.2 - w.2.2))) := by
            unfold euclSq dotProduct; fun_prop
          exact (h1.add h2.continuousAt).congr (Filter.Eventually.of_forall fun w ↦ by
            dsimp [penFn]; ring)
        set η' := (r - ψ q) / 4
        have hη' : 0 < η' := by dsimp [η']; linarith
        have hu_ev : ∀ᶠ w in 𝓝 q, u w.1.1 w.1.2 < u q.1.1 q.1.2 + η' :=
          (continuous_fst.tendsto q).eventually (hu_usc q.1 (u q.1.1 q.1.2 + η') (by linarith))
        have hv_ev : ∀ᶠ w in 𝓝 q, -v w.2.1 w.2.2 < -v q.2.1 q.2.2 + η' :=
          (continuous_snd.tendsto q).eventually
            (hv_lsc.neg q.2 (-v q.2.1 q.2.2 + η') (by dsimp; linarith))
        have hp_ev : ∀ᶠ w in 𝓝 q, penFn w < penFn q + η' :=
          hc.tendsto.eventually (Iio_mem_nhds (by linarith))
        refine nhdsWithin_le_nhds ?_
        filter_upwards [hu_ev, hv_ev, hp_ev] with w hw1 hw2 hw3
        have hψ_q : ψ q = u q.1.1 q.1.2 + (-v q.2.1 q.2.2) + penFn q := by
          dsimp [ψ, uδ, penFn]; ring
        have hψ_w : ψ w = u w.1.1 w.1.2 + (-v w.2.1 w.2.2) + penFn w := by
          dsimp [ψ, uδ, penFn]; ring
        have hη'_eq : 4 * η' = r - ψ q := by dsimp [η']; ring
        linarith [hw1, hw2, hw3, hψ_q, hψ_w, hη'_eq]
      have hneDD : (D ×ˢ D).Nonempty := ⟨((t₀, x₀), (t₀, x₀)), ⟨hz₀_D, hz₀_D⟩⟩
      obtain ⟨qm, ⟨htk, hsk⟩, hmax_k⟩ := hψ_usc.exists_isMaxOn hneDD (hD_comp.prod hD_comp)
      set tk := qm.1.1; set xk := qm.1.2; set sk := qm.2.1; set yk := qm.2.2
      have hge0 : uδ t₀ x₀ - v t₀ x₀ ≤ uδ tk xk - v sk yk -
          (α / 2) * ((tk - sk) ^ 2 + euclSq (xk - yk)) := by
        have h : ψ ((t₀, x₀), (t₀, x₀)) ≤ ψ ((tk, xk), (sk, yk)) :=
          hmax_k (show ((t₀, x₀), (t₀, x₀)) ∈ D ×ˢ D from ⟨hz₀_D, hz₀_D⟩)
        have h0 : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
        dsimp only [ψ] at h; rw [sub_self, h0] at h
        linarith
      refine ⟨tk, sk, xk, yk, htk, hsk, hge0, fun t s x y ↦ ?_⟩
      by_cases hts : (t, x) ∈ D ∧ (s, y) ∈ D
      · have h : ψ ((t, x), (s, y)) ≤ ψ ((tk, xk), (sk, yk)) :=
          hmax_k (show ((t, x), (s, y)) ∈ D ×ˢ D from hts)
        have hu1 : uE t x = uδ t x := ite_eq_left hts.1
        have hv1 : vE s y = v s y := ite_eq_left hts.2
        have hu2 : uE tk xk = uδ tk xk := ite_eq_left htk
        have hv2 : vE sk yk = v sk yk := ite_eq_left hsk
        rw [hu1, hv1, hu2, hv2]; exact h
      · have hle_out : uE t x - vE s y ≤ 0 := by
          dsimp [uE, vE]
          by_cases ht : (t, x) ∈ D
          · have hs : (s, y) ∉ D := fun hs ↦ hts ⟨ht, hs⟩
            rw [ite_eq_left ht, ite_eq_right hs]; dsimp [M']
            linarith [(abs_le.mp (huδ_bd t ht.1 x ht.2)).2]
          · rw [ite_eq_right ht]; split_ifs with hs
            · dsimp [M', Mδ]
              linarith [(abs_le.mp (hv_bd s ⟨hs.1.1, hs.1.2.trans hT'_lt.le⟩ y hs.2)).1,
                div_nonneg hδ.le (sub_pos.mpr hT'_lt).le]
            · dsimp [M', Mδ]; linarith [div_nonneg hδ.le (sub_pos.mpr hT'_lt).le]
        have hpen_nn : 0 ≤ (α / 2) * ((t - s) ^ 2 + euclSq (x - y)) :=
          mul_nonneg (by dsimp [α]; positivity) (add_nonneg (sq_nonneg _) (euclSq_nonneg _))
        have hu_tk : uE tk xk = uδ tk xk := ite_eq_left htk
        have hv_sk : vE sk yk = v sk yk := ite_eq_left hsk
        rw [hu_tk, hv_sk]; linarith
    choose ts ss xs ys htD hsD hge hmaxE using hdoub
    obtain ⟨⟨⟨tb, xb⟩, ⟨sb, yb⟩⟩, ⟨htb, hsb⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hD_comp.prod hD_comp).tendsto_subseq (x := fun k ↦ ((ts k, xs k), (ss k, ys k)))
        fun k ↦ ⟨htD k, hsD k⟩
    have h1_l : Tendsto (fun j ↦ (ts (φ j), xs (φ j))) atTop (𝓝 (tb, xb)) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have h2_l : Tendsto (fun j ↦ (ss (φ j), ys (φ j))) atTop (𝓝 (sb, yb)) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hpen_bd : ∀ k : ℕ,
        ((k : ℝ) + 1) * ((ts k - ss k) ^ 2 + euclSq (xs k - ys k)) ≤ 4 * Mδ := by
      intro k; have h1 := hge k
      have h2 : uδ (ts k) (xs k) - v (ss k) (ys k) ≤ 2 * Mδ := by
        linarith [(abs_le.mp (huδ_bd (ts k) (htD k).1 (xs k) (htD k).2)).2,
          (abs_le.mp (hv_bd (ss k) ⟨(hsD k).1.1, (hsD k).1.2.trans hT'_lt.le⟩ (ys k) (hsD k).2)).1,
          div_nonneg hδ.le (sub_pos.mpr hT'_lt).le]
      linarith
    have hsq_lim : Tendsto (fun j ↦ (ts (φ j) - ss (φ j)) ^ 2 + euclSq (xs (φ j) - ys (φ j)))
        atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ add_nonneg (sq_nonneg _) (euclSq_nonneg _))
        (fun j ↦ (le_div_iff₀' (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)).mpr (hpen_bd (φ j)))
        (show Tendsto (fun j ↦ (4 * Mδ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) from by
          have ht : Tendsto (fun j ↦ (4 * Mδ) * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 ((4 * Mδ) * 0)) :=
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              hφ_mono.tendsto_atTop).const_mul (4 * Mδ)
          rw [mul_zero] at ht; exact ht.congr fun j ↦ mul_one_div (4 * Mδ) ((φ j : ℝ) + 1))
    have hts_eq : (tb, xb) = (sb, yb) := by
      have hc : Continuous fun q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
          (q.1.1 - q.2.1) ^ 2 + euclSq (q.1.2 - q.2.2) := by unfold euclSq dotProduct; fun_prop
      have h0 : (tb - sb) ^ 2 + euclSq (xb - yb) = 0 :=
        tendsto_nhds_unique (hc.continuousAt.tendsto.comp (h1_l.prodMk_nhds h2_l)) hsq_lim
      have ht0 : (tb - sb) ^ 2 = 0 :=
        le_antisymm (by linarith [euclSq_nonneg (xb - yb)]) (sq_nonneg _)
      have hx0 : euclSq (xb - yb) = 0 :=
        le_antisymm (by linarith [sq_nonneg (tb - sb)]) (euclSq_nonneg _)
      exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp ht0))
        (sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp hx0))
    have h2_l' : Tendsto (fun j ↦ (ss (φ j), ys (φ j))) atTop (𝓝 (tb, xb)) := hts_eq ▸ h2_l
    have hdiff_ge : uδ t₀ x₀ - v t₀ x₀ ≤ uδ tb xb - v tb xb := by
      by_contra hlt; push Not at hlt
      set ε := ((uδ t₀ x₀ - v t₀ x₀) - (uδ tb xb - v tb xb)) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨j, hju, hjv⟩ :=
        ((h1_l.eventually (huδ_usc (tb, xb) htb (uδ tb xb + ε) (by linarith))).and
          (h2_l'.eventually (hv_lsc (tb, xb) (v tb xb - ε) (by linarith)))).exists
      have h1 := hge (φ j)
      have hpen_nn : 0 ≤ (((φ j : ℝ) + 1) / 2) *
          ((ts (φ j) - ss (φ j)) ^ 2 + euclSq (xs (φ j) - ys (φ j))) :=
        mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (euclSq_nonneg _))
      have hε_eq : 3 * ε = (uδ t₀ x₀ - v t₀ x₀) - (uδ tb xb - v tb xb) := by dsimp [ε]; ring
      linarith [hju, hjv, h1, hpen_nn, hε_eq]
    have htb_pos : 0 < tb := lt_of_le_of_ne htb.1.1 fun h0 ↦ by
      have h := hinit xb htb.2
      dsimp [uδ] at hdiff_ge; rw [← h0, sub_zero] at hdiff_ge
      linarith [div_nonneg hδ.le hT.le]
    have htb_lt : tb < T' := lt_of_le_of_ne htb.1.2 fun h1 ↦ by
      have h := hneg_T' xb htb.2; rw [h1] at hdiff_ge; linarith
    have hxb_int : xb ∈ K \ Γ := ⟨htb.2, fun hmem ↦ by
      have h := hbdy tb ⟨htb.1.1, htb.1.2.trans_lt hT'_lt⟩ xb hmem
      dsimp [uδ] at hdiff_ge
      linarith [div_nonneg hδ.le (sub_pos.mpr (htb.1.2.trans_lt hT'_lt)).le]⟩
    have hO : IsOpen (Ioo 0 T' ×ˢ (K \ Γ)) := isOpen_Ioo.prod hopen
    have hev_int : ∀ᶠ j in atTop,
        (ts (φ j), xs (φ j)) ∈ Ioo 0 T' ×ˢ (K \ Γ) ∧
        (ss (φ j), ys (φ j)) ∈ Ioo 0 T' ×ˢ (K \ Γ) :=
      (h1_l.eventually (hO.mem_nhds ⟨⟨htb_pos, htb_lt⟩, hxb_int⟩)).and
        (h2_l'.eventually (hO.mem_nhds ⟨⟨htb_pos, htb_lt⟩, hxb_int⟩))
    have hpen_zero : Tendsto (fun j ↦ ((φ j : ℝ) + 1) *
        ((ts (φ j) - ss (φ j)) ^ 2 + euclSq (xs (φ j) - ys (φ j)))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hu_ev := h1_l.eventually (huδ_usc (tb, xb) htb (uδ tb xb + ε / 8) (by linarith))
      have hv_ev := h2_l'.eventually (hv_lsc (tb, xb) (v tb xb - ε / 8) (by linarith))
      have htb_ge : ∀ k : ℕ, uδ tb xb - v tb xb ≤ uδ (ts k) (xs k) - v (ss k) (ys k) -
          (((k : ℝ) + 1) / 2) * ((ts k - ss k) ^ 2 + euclSq (xs k - ys k)) := fun k ↦ by
        have h := hmaxE k tb tb xb xb
        have h0 : euclSq (xb - xb) = 0 := by simp [euclSq]
        dsimp only [uE, vE] at h
        rw [ite_eq_left htb, ite_eq_left htb, ite_eq_left (htD k), ite_eq_left (hsD k),
          sub_self, h0] at h
        linarith
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hu_ev.and hv_ev)
      refine ⟨J, fun j hj ↦ ?_⟩
      obtain ⟨hju, hjv⟩ := hJ j hj
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (euclSq_nonneg _)))]
      linarith [htb_ge (φ j)]
    have hω_arg : Tendsto (fun j ↦ ((φ j : ℝ) + 1) *
        ((ts (φ j) - ss (φ j)) ^ 2 + euclSq (xs (φ j) - ys (φ j))) +
        |ts (φ j) - ss (φ j)| + euclNorm (xs (φ j) - ys (φ j))) atTop (𝓝 0) := by
      have ht_lim : Tendsto (fun j ↦ |ts (φ j) - ss (φ j)|) atTop (𝓝 0) := by
        have h1 := ((continuous_fst.tendsto _).comp h1_l).sub
          ((continuous_fst.tendsto _).comp h2_l')
        have h1' : Tendsto (fun j ↦ ts (φ j) - ss (φ j)) atTop (𝓝 0) := by
          simpa [sub_self] using h1
        have h2 : Tendsto (fun j ↦ |ts (φ j) - ss (φ j)|) atTop (𝓝 |0|) :=
          continuous_abs.continuousAt.tendsto.comp h1'
        rwa [abs_zero] at h2
      have hx_lim : Tendsto (fun j ↦ euclNorm (xs (φ j) - ys (φ j))) atTop (𝓝 0) := by
        have h1 := ((continuous_snd.tendsto _).comp h1_l).sub
          ((continuous_snd.tendsto _).comp h2_l')
        have h1' : Tendsto (fun j ↦ xs (φ j) - ys (φ j)) atTop (𝓝 0) := by
          simpa [sub_self] using h1
        have hc : Continuous (euclNorm : (Fin n → ℝ) → ℝ) := by
          unfold euclNorm euclSq dotProduct; fun_prop
        have h2 : Tendsto (fun j ↦ euclNorm (xs (φ j) - ys (φ j))) atTop (𝓝 (euclNorm 0)) :=
          hc.continuousAt.tendsto.comp h1'
        have h0 : euclNorm (0 : Fin n → ℝ) = 0 := by simp [euclNorm, euclSq]
        rwa [h0] at h2
      simpa using (hpen_zero.add ht_lim).add hx_lim
    have hω_ev : ∀ᶠ j in atTop,
        ω (((φ j : ℝ) + 1) * ((ts (φ j) - ss (φ j)) ^ 2 + euclSq (xs (φ j) - ys (φ j))) +
          |ts (φ j) - ss (φ j)| + euclNorm (xs (φ j) - ys (φ j))) < δ / T ^ 2 :=
      (hω_cont.tendsto.comp hω_arg).eventually (Iio_mem_nhds (by rw [hω_zero]; positivity))
    obtain ⟨j, ⟨htj_int, hsj_int⟩, hωj⟩ := (hev_int.and hω_ev).exists
    set α : ℝ := (φ j : ℝ) + 1
    have hα : 0 < α := by positivity
    set δCI : ℝ := 1 / (2 * α)
    have hδCI : 0 < δCI := by positivity
    have hα'_eq : α + 2 * δCI * α ^ 2 = 2 * α := by dsimp [δCI]; field_simp [hα.ne']; ring
    obtain ⟨X, Y, hUuE, hVvE, hblk, _, _, _⟩ :=
      parabolic_crandall_ishii_general (M := M') (α := α) (δ := δCI)
        (by dsimp [M', Mδ]; positivity) hα hδCI huE_bd hvE_bd huE_usc hvE_lsc (hmaxE (φ j))
    set tj := ts (φ j); set xj := xs (φ j); set sj := ss (φ j); set yj := ys (φ j)
    set aj := α * (tj - sj); set pj := α • (xj - yj)
    have hT_sub_tj : T - tj ≠ 0 := sub_ne_zero.mpr (by linarith [htj_int.1.2, hT'_lt])
    have hF1 : aj + δ / (T - tj) ^ 2 + F tj xj (u tj xj) pj X ≤ 0 := by
      obtain ⟨as, xs', bs, ps, Xs, hJ, ha_l, hx_l, hu_l, hb_l, hp_l, hX_l⟩ := hUuE
      have hev : ∀ᶠ m in atTop, (as m, xs' m) ∈ Ioo 0 T' ×ˢ (K \ Γ) :=
        (ha_l.prodMk_nhds hx_l).eventually (hO.mem_nhds htj_int)
      have hu_orig : Tendsto (fun m ↦ u (as m) (xs' m)) atTop (𝓝 (u tj xj)) := by
        have hpen_l : Tendsto (fun m ↦ δ / (T - as m)) atTop (𝓝 (δ / (T - tj))) :=
          ((continuousAt_const (y := δ)).div
            ((continuousAt_const (y := T)).sub (continuousAt_id (x := tj)))
            (by dsimp; exact hT_sub_tj)).tendsto.comp ha_l
        have hsum := hu_l.add hpen_l
        have heq_tj : uE tj xj + δ / (T - tj) = u tj xj := by
          dsimp [uE, uδ]; rw [ite_eq_left (htD (φ j))]; ring
        rw [heq_tj] at hsum
        refine hsum.congr' (hev.mono fun m hm ↦ ?_)
        have hmD : (as m, xs' m) ∈ D := ⟨⟨hm.1.1.le, hm.1.2.le⟩, hm.2.1⟩
        dsimp [uE, uδ]; rw [ite_eq_left hmD]; ring
      have hshift_b : Tendsto (fun m ↦ bs m + δ / (T - as m) ^ 2) atTop
          (𝓝 (aj + δ / (T - tj) ^ 2)) :=
        hb_l.add (((continuousAt_const (y := δ)).div
          (((continuousAt_const (y := T)).sub (continuousAt_id (x := tj))).pow 2)
          (pow_ne_zero 2 (by dsimp; exact hT_sub_tj))).tendsto.comp ha_l)
      have hF_l := hshift_b.add (hF_cont.continuousAt.tendsto.comp
        (ha_l.prodMk_nhds (hx_l.prodMk_nhds (hu_orig.prodMk_nhds (hp_l.prodMk_nhds hX_l)))))
      refine le_of_tendsto hF_l (hev.mono fun m hm ↦ ?_)
      have hJuδ : memParaSuperjet2 uδ (as m) (xs' m) (bs m) (ps m) (Xs m) := by
        refine ⟨(hJ m).1, fun ε hε ↦ ?_⟩
        filter_upwards [(hJ m).2 ε hε, hO.mem_nhds hm] with z hz hzO
        have hmD : (as m, xs' m) ∈ D := ⟨⟨hm.1.1.le, hm.1.2.le⟩, hm.2.1⟩
        have hzD : z ∈ D := ⟨⟨hzO.1.1.le, hzO.1.2.le⟩, hzO.2.1⟩
        simpa [uE, hmD, hzD] using hz
      have hJu := memParaSuperjet2_add_barrier hδ (hm.1.2.trans hT'_lt) hJuδ
      exact hsub (as m) ⟨hm.1.1, hm.1.2.trans hT'_lt⟩ (xs' m) hm.2
        (bs m + δ / (T - as m) ^ 2) (ps m) (Xs m) hJu
    have hF2 : 0 ≤ aj + F sj yj (v sj yj) pj Y := by
      obtain ⟨as, ys', bs, ps, Ys, hJ, ha_l, hy_l, hv_l, hb_l, hp_l, hY_l⟩ := hVvE
      have hev : ∀ᶠ m in atTop, (as m, ys' m) ∈ Ioo 0 T' ×ˢ (K \ Γ) :=
        (ha_l.prodMk_nhds hy_l).eventually (hO.mem_nhds hsj_int)
      have hv_orig : Tendsto (fun m ↦ v (as m) (ys' m)) atTop (𝓝 (v sj yj)) := by
        have heq_sj : vE sj yj = v sj yj := by dsimp [vE]; rw [ite_eq_left (hsD (φ j))]
        rw [← heq_sj]
        refine hv_l.congr' (hev.mono fun m hm ↦ ?_)
        have hmD : (as m, ys' m) ∈ D := ⟨⟨hm.1.1.le, hm.1.2.le⟩, hm.2.1⟩
        dsimp [vE]; rw [ite_eq_left hmD]
      have hF_l := hb_l.add (hF_cont.continuousAt.tendsto.comp
        (ha_l.prodMk_nhds (hy_l.prodMk_nhds (hv_orig.prodMk_nhds (hp_l.prodMk_nhds hY_l)))))
      refine ge_of_tendsto hF_l (hev.mono fun m hm ↦ ?_)
      have hJv : memParaSubjet2 v (as m) (ys' m) (bs m) (ps m) (Ys m) := by
        refine ⟨(hJ m).1, fun ε hε ↦ ?_⟩
        filter_upwards [(hJ m).2 ε hε, hO.mem_nhds hm] with z hz hzO
        have hmD : (as m, ys' m) ∈ D := ⟨⟨hm.1.1.le, hm.1.2.le⟩, hm.2.1⟩
        have hzD : z ∈ D := ⟨⟨hzO.1.1.le, hzO.1.2.le⟩, hzO.2.1⟩
        simpa [vE, hmD, hzD] using hz
      exact hsup (as m) ⟨hm.1.1, hm.1.2.trans hT'_lt⟩ (ys' m) hm.2 (bs m) (ps m) (Ys m) hJv
    have hv_lt_u : v sj yj ≤ u tj xj := by
      have h1 := hge (φ j)
      have hpen_nn : 0 ≤ (α / 2) * ((tj - sj) ^ 2 + euclSq (xj - yj)) :=
        mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (euclSq_nonneg _))
      dsimp [uδ] at h1
      linarith [div_nonneg hδ.le (sub_pos.mpr (htj_int.1.2.trans hT'_lt)).le]
    have hprop_s := hProp tj xj (v sj yj) (u tj xj) pj X hv_lt_u
    have hstruct_s := hStruct α tj sj xj yj (v sj yj) X Y hα (by rwa [hα'_eq] at hblk)
    have hbar_lb : δ / T ^ 2 ≤ δ / (T - tj) ^ 2 :=
      div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos (sub_pos.mpr (htj_int.1.2.trans hT'_lt)))
        (pow_le_pow_left₀ (sub_pos.mpr (htj_int.1.2.trans hT'_lt)).le
          (by linarith [htj_int.1.1]) 2)
    linarith [hF1, hF2, hprop_s, hstruct_s, hbar_lb, hωj]
  by_contra hlt; push Not at hlt
  set δ := (u t₀ x₀ - v t₀ x₀) * (T - t₀) / 2
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) (sub_pos.mpr ht₀.2)) (by norm_num)
  have h1 := hbar δ hδ
  have h2 : δ / (T - t₀) = (u t₀ x₀ - v t₀ x₀) / 2 := by
    dsimp [δ]; field_simp [sub_ne_zero.mpr ht₀.2.ne']
  linarith

end ParabolicCrandallIshii

end OptimizationDynamics.PDE.Viscosity
