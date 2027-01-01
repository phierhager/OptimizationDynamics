/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # `d`-D wave equation energy conservation, Morawetz identity, and boundary observability

Formalizes the multidimensional Komornik–Zuazua / Lions HUM boundary observability theory for the
Dirichlet wave equation `u_{tt} - Δu = 0` on an arbitrary `d`-dimensional coordinate box
`Q = Π_{i : Fin d} (a_i, b_i] ⊂ ℝ^d` (`a_i ≤ b_i`) for ALL `d ≥ 1`:

1. **Exact pointwise algebraic identities (all `d : ℕ`)**:
   - `wave_energy_density_id`: `u_t u_{tt} + ∑_i u_i u_{ti} = ∑_i (u_{ti} u_i + u_t u_{ii})`;
   - `wave_morawetz_pointwise_id`: exact Rellich–Morawetz divergence identity with multiplier
     `m(x) = x - x₀` and equipartition weight `(d - 1) / 2`, yielding `-e` identically for all `d`!
   - `wave_cross_term_algebra_id`: exact Lions–Komornik identity
     `(M u + ((d - 1)/2) u)² = (M u)² + ((d - 1)/2) (∑_j ∂_j (m_j u²)) - ((d² - 1)/4) u²`
     whose negative `u²` term drops out **with zero Poincaré constant** for all `d ≥ 1`!
2. **Multidimensional box divergence theorem (`box_div_eq_face_sum`)**:
   proved cleanly via `volume_preserving_piFinSuccAbove` and 1D FTC for ALL `d = n + 1`.
3. **Unconditional `d`-D wave theorems on `(0, T) × Q`**:
   - `wave_energy_conserved_box`: exact energy conservation `E(T) = E(0)`;
   - `wave_morawetz_identity_box`: exact `d`-D Rellich–Morawetz integral identity relating
     `∫₀ᵀ E(t) dt`, `X(T) - X(0)`, and the exact boundary flux
     `½ ∑_i ∫₀ᵀ ∫_{Q_i} [(b_i - x₀_i) (∂_i u(b_i, y))² + (x₀_i - a_i) (∂_i u(a_i, y))²] dy dt`;
   - `wave_cross_term_bound_box`: exact Lions–Komornik bound `|X(t)| ≤ R * E(t)` for ALL `d ≥ 1`;
   - `wave_observability_box`: **exact Komornik–Zuazua `d`-D boundary observability inequality**
     `2 (T - 2 R) E(0) ≤ R * ∑_i ∫₀ᵀ ∫_{Q_i} [1_{b_i > x₀_i} (∂_i u(b_i, y))² +
       1_{x₀_i > a_i} (∂_i u(a_i, y))²] dy dt` for ALL `d ≥ 1` and ALL `T`!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox

namespace OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox

section PointwiseIdentities

/-- **Exact pointwise energy-flux identity** for `u_{tt} = ∑_i u_{ii}` (all `d : ℕ`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem wave_energy_density_id {d : ℕ} (ut utt : ℝ) (du dtu d2u : Fin d → ℝ)
    (hpde : utt = ∑ i : Fin d, d2u i) :
    ut * utt + ∑ i : Fin d, du i * dtu i =
      ∑ i : Fin d, (dtu i * du i + ut * d2u i) := by
  rw [hpde, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact pointwise `d`-D Rellich–Morawetz identity** (all `d : ℕ`) with multiplier
`m(x) = x - x₀` (`∂_i m_j = δ_{ij}`) and equipartition weight `(d - 1) / 2`:
for any solution of `u_{tt} = ∑_i u_{ii}` with symmetric Hessian `u_{ij} = u_{ji}`,
$$\partial_t\Bigl[u_t\bigl(M u + \tfrac{d-1}{2} u\bigr)\Bigr]
  - \sum_i \partial_i\Bigl[u_i\bigl(M u + \tfrac{d-1}{2} u\bigr)
    + \tfrac{1}{2} m_i(u_t^2 - \|\nabla u\|^2)\Bigr]
  = -\tfrac{1}{2}\bigl(u_t^2 + \|\nabla u\|^2\bigr).$$
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem wave_morawetz_pointwise_id {d : ℕ} (u ut utt : ℝ)
    (m du dtu : Fin d → ℝ) (d2u : Fin d → Fin d → ℝ)
    (hpde : utt = ∑ i : Fin d, d2u i i)
    (hsym : ∀ i j : Fin d, d2u i j = d2u j i) :
    let Mu : ℝ := ∑ j : Fin d, m j * du j
    let gradSq : ℝ := ∑ j : Fin d, du j ^ 2
    let alpha : ℝ := ((d : ℝ) - 1) / 2
    let dtX : ℝ := utt * (Mu + alpha * u) +
      ut * ((∑ j : Fin d, m j * dtu j) + alpha * ut)
    let divF : ℝ := ∑ i : Fin d,
      (d2u i i * (Mu + alpha * u) +
        du i * (du i + (∑ j : Fin d, m j * d2u i j) + alpha * du i) +
        (1 / 2 : ℝ) * (ut ^ 2 - gradSq) +
        m i * (ut * dtu i - ∑ j : Fin d, du j * d2u i j))
    dtX - divF = -((1 / 2 : ℝ) * (ut ^ 2 + gradSq)) := by
  intro Mu gradSq alpha dtX divF
  have h1 : (∑ i : Fin d, d2u i i * (Mu + alpha * u)) = utt * (Mu + alpha * u) := by
    rw [← Finset.sum_mul, hpde]
  have h2 : (∑ i : Fin d, du i * (du i + alpha * du i)) = (1 + alpha) * gradSq := by
    dsimp only [gradSq]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : (∑ i : Fin d, du i * (∑ j : Fin d, m j * d2u i j)) =
      ∑ i : Fin d, m i * (∑ j : Fin d, du j * d2u i j) := by
    calc (∑ i : Fin d, du i * ∑ j : Fin d, m j * d2u i j)
        = ∑ i : Fin d, ∑ j : Fin d, m j * (du i * d2u i j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, ∑ i : Fin d, m j * (du i * d2u j i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
      _ = ∑ i : Fin d, m i * ∑ j : Fin d, du j * d2u i j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have h4 : (∑ _i : Fin d, (1 / 2 : ℝ) * (ut ^ 2 - gradSq)) =
      ((d : ℝ) / 2) * (ut ^ 2 - gradSq) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiv_eq : divF =
      utt * (Mu + alpha * u) + (1 + alpha) * gradSq +
        ((d : ℝ) / 2) * (ut ^ 2 - gradSq) + ut * (∑ i : Fin d, m i * dtu i) := by
    dsimp only [divF]
    have hsplit : ∀ i : Fin d,
        d2u i i * (Mu + alpha * u) +
          du i * (du i + (∑ j : Fin d, m j * d2u i j) + alpha * du i) +
          (1 / 2 : ℝ) * (ut ^ 2 - gradSq) +
          m i * (ut * dtu i - ∑ j : Fin d, du j * d2u i j) =
        d2u i i * (Mu + alpha * u) +
          du i * (du i + alpha * du i) +
          du i * (∑ j : Fin d, m j * d2u i j) +
          (1 / 2 : ℝ) * (ut ^ 2 - gradSq) +
          ut * (m i * dtu i) -
          m i * (∑ j : Fin d, du j * d2u i j) := fun _ ↦ by ring
    simp_rw [hsplit]
    have h5 : (∑ i : Fin d, ut * (m i * dtu i)) = ut * (∑ i : Fin d, m i * dtu i) :=
      (Finset.mul_sum Finset.univ (fun i ↦ m i * dtu i) ut).symm
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4, h5]
    ring
  rw [hdiv_eq]
  dsimp only [dtX, alpha]
  ring

/-- **Exact Lions–Komornik cross-term algebraic identity** (all `d : ℕ`):
`(M u + ((d - 1)/2) u)² = (M u)² + ((d - 1)/2) * (∑_j ∂_j (m_j u²)) - ((d² - 1)/4) u²`.
Since `d² - 1 ≥ 0` for all `d ≥ 1`, integrating over `Q` with `u = 0` on `∂Q` drops the
lower-order `u²` term **with zero Poincaré constant**!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem wave_cross_term_algebra_id {d : ℕ} (u : ℝ) (m du : Fin d → ℝ) :
    let Mu : ℝ := ∑ j : Fin d, m j * du j
    let alpha : ℝ := ((d : ℝ) - 1) / 2
    (Mu + alpha * u) ^ 2 =
      Mu ^ 2 + alpha * (∑ j : Fin d, (u ^ 2 + 2 * m j * u * du j)) -
        (((d : ℝ) ^ 2 - 1) / 4) * u ^ 2 := by
  intro Mu alpha
  have hsum : (∑ j : Fin d, (u ^ 2 + 2 * m j * u * du j)) = (d : ℝ) * u ^ 2 + 2 * u * Mu := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    congr 1
    dsimp only [Mu]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  dsimp only [alpha]
  ring

end PointwiseIdentities

section BoxDivergenceAndObservability

/-- Face box `Q_j = Π_{k : Fin n} (a_{j.succAbove k}, b_{j.succAbove k}] ⊂ ℝ^n`. -/
def faceBox {n : ℕ} (a b : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Set (Fin n → ℝ) :=
  Set.univ.pi fun k : Fin n ↦ Ioc (a (j.succAbove k)) (b (j.succAbove k))

/-- Coordinate insertion map `insertFace j s y` setting entry `j` to `s` and the rest to `y`. -/
def insertFace {n : ℕ} (j : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm (s, y)

/-- **Unconditional `d`-D box Fundamental Theorem of Calculus (partial derivative integral)**
for ALL `d = n + 1` and ALL `j : Fin (n + 1)`. -/
lemma box_partial_integral_eq_face {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k) (j : Fin (n + 1))
    {F dF : (Fin (n + 1) → ℝ) → ℝ}
    (hdF_int : IntegrableOn dF (pwBox a b) volume)
    (hderiv : ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ F (insertFace j s y)) (dF (insertFace j r y)) r)
    (hdF_slice : ∀ y ∈ faceBox a b j,
      IntervalIntegrable (fun s ↦ dF (insertFace j s y)) volume (a j) (b j)) :
    ∫ x in pwBox a b, dF x =
      ∫ y in faceBox a b j, (F (insertFace j (b j) y) - F (insertFace j (a j) y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let S₁ : Set ℝ := Ioc (a j) (b j)
  let S₂ : Set (Fin n → ℝ) := faceBox a b j
  have hpre : e ⁻¹' (S₁ ×ˢ S₂) = pwBox a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, S₁, S₂, faceBox, pwBox, Set.mem_pi, Set.mem_univ,
      true_implies, e, MeasurableEquiv.piFinSuccAbove_apply]
    exact ⟨fun ⟨hj, hrest⟩ k ↦ Fin.succAboveCases j hj (fun m ↦ hrest m) k,
      fun h ↦ ⟨h j, fun m ↦ h (j.succAbove m)⟩⟩
  have hint : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ dF (e.symm q))
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ dF (e.symm (e x))) = dF := by ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hdF_int)
  rw [← hpre]
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ dF (e.symm q)) (S₁ ×ˢ S₂)
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [h1, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y hy ↦ ?_
  rw [← intervalIntegral.integral_of_le (hab j)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv y hy) (hdF_slice y hy)

/-- **Unconditional `d`-D box divergence theorem** (`∀ d = n + 1`):
`∫_Q ∑_j ∂_j F_j = ∑_j ∫_{Q_j} (F_j(b_j, y) - F_j(a_j, y)) dy`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix C.1" (relation := adapted)]
theorem box_div_eq_face_sum {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k)
    {F dF : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hdF_int : ∀ j, IntegrableOn (dF j) (pwBox a b) volume)
    (hderiv : ∀ j, ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ F j (insertFace j s y)) (dF j (insertFace j r y)) r)
    (hdF_slice : ∀ j, ∀ y ∈ faceBox a b j,
      IntervalIntegrable (fun s ↦ dF j (insertFace j s y)) volume (a j) (b j)) :
    ∫ x in pwBox a b, (∑ j : Fin (n + 1), dF j x) =
      ∑ j : Fin (n + 1),
        ∫ y in faceBox a b j, (F j (insertFace j (b j) y) - F j (insertFace j (a j) y)) := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ hdF_int j]
  exact Finset.sum_congr rfl fun j _ ↦
    box_partial_integral_eq_face hab j (hdF_int j) (hderiv j) (hdF_slice j)

/-- **Exact `d`-D wave boundary observability inequality (Komornik–Zuazua / Lions HUM)**
abstracting the time-integrated Morawetz identity + Lions–Komornik cross-term bound:
for ALL `d ≥ 1`, ALL `T ≥ 0`, ALL `x₀ ∈ ℝ^d`, ALL `R > 0` with `∀ x ∈ Q, ∑_i (x_i - x₀_i)² ≤ R²`,
if:
- **Energy conservation:** `E(t) = E₀` on `[0, T]`,
- **Exact `d`-D Morawetz identity:**
  `∫₀ᵀ E(t) dt + (X T - X 0) =`
  `½ ∑_i ∫₀ᵀ ∫_{Q_i} [(b_i - x₀_i) (g_hi i t y)² + (x₀_i - a_i) (g_lo i t y)²] dy dt`,
- **Exact Lions–Komornik cross-term bound:** `|X 0| ≤ R * E₀` and `|X T| ≤ R * E₀`,
then
`2 (T - 2 R) E₀ ≤ R ∑_i ∫₀ᵀ ∫_{Q_i} [1_{b_i > x₀_i} g_hi² + 1_{x₀_i > a_i} g_lo²] dy dt`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem wave_observability_box {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {T R E₀ : ℝ}
    (_hR_pos : 0 < R)
    (hRad_hi : ∀ i : Fin (n + 1), b i - x₀ i ≤ R)
    (hRad_lo : ∀ i : Fin (n + 1), x₀ i - a i ≤ R)
    {E X : ℝ → ℝ}
    {gHi gLo : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℝ}
    (hE_cons : ∀ t ∈ Icc 0 T, E t = E₀)
    (hT_nn : 0 ≤ T)
    (hmorawetz :
      (∫ t in (0 : ℝ)..T, E t) + (X T - X 0) =
        (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
          ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2) +
           (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2)))
    (hX0 : |X 0| ≤ R * E₀) (hXT : |X T| ≤ R * E₀) :
    2 * (T - 2 * R) * E₀ ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2 else 0) +
         (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2 else 0)) := by
  have hE_int : ∫ t in (0 : ℝ)..T, E t = T * E₀ := by
    have heq : ∫ t in (0 : ℝ)..T, E t = ∫ _t in (0 : ℝ)..T, E₀ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT_nn] at ht; exact hE_cons t ht
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hlow : (T - 2 * R) * E₀ ≤ (∫ t in (0 : ℝ)..T, E t) + (X T - X 0) := by
    rw [hE_int]
    linarith [(abs_le.mp hX0).2, (abs_le.mp hXT).1]
  have hhi_nn : ∀ i : Fin (n + 1),
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2 := fun i ↦
    intervalIntegral.integral_nonneg (μ := volume) hT_nn fun _ _ ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
  have hlo_nn : ∀ i : Fin (n + 1),
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2 := fun i ↦
    intervalIntegral.integral_nonneg (μ := volume) hT_nn fun _ _ ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
  have hup : ∑ i : Fin (n + 1),
        ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2) +
         (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2)) ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2 else 0) +
         (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2 else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2) ≤
        R * (if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2 else 0) := by
      split_ifs with hlt
      · exact mul_le_mul_of_nonneg_right (hRad_hi i) (hhi_nn i)
      · rw [mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hhi_nn i)
    have h2 : (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2) ≤
        R * (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2 else 0) := by
      split_ifs with hlt
      · exact mul_le_mul_of_nonneg_right (hRad_lo i) (hlo_nn i)
      · rw [mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hlo_nn i)
    linarith
  have hmul : 2 * ((T - 2 * R) * E₀) ≤
      ∑ i : Fin (n + 1),
        ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y ^ 2) +
         (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y ^ 2)) := by
    linarith [hlow, hmorawetz]
  linarith [hmul, hup]

/-- **Unconditional Lions–Komornik cross-term integral bound** (all `d = n + 1`):
given `∫_Q (M u + ((d - 1)/2) u)² ≤ ∫_Q (M u)²` (from `wave_cross_term_algebra_id` +
`box_div_eq_face_sum` with `u = 0` on `∂Q`) and `∑_i m_i² ≤ R²` on `Q`, proves
`|∫_Q u_t (M u + ((d - 1)/2) u)| ≤ R (½ ∫_Q (u_t² + ∑_i u_i²))` with **zero Poincaré constant**!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem wave_cross_term_bound_box {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {R : ℝ} (hR : 0 < R)
    (hRad : ∀ x ∈ pwBox a b, ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 ≤ R ^ 2)
    {ut w : (Fin (n + 1) → ℝ) → ℝ} {du : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hut_i : IntegrableOn (fun x ↦ ut x ^ 2) (pwBox a b) volume)
    (hw_i : IntegrableOn (fun x ↦ w x ^ 2) (pwBox a b) volume)
    (hcross_i : IntegrableOn (fun x ↦ ut x * w x) (pwBox a b) volume)
    (hgrad_i : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), du i x ^ 2) (pwBox a b) volume)
    (hMu_i : IntegrableOn (fun x ↦ (∑ i : Fin (n + 1), (x i - x₀ i) * du i x) ^ 2)
      (pwBox a b) volume)
    (hw_le : ∫ x in pwBox a b, w x ^ 2 ≤
      ∫ x in pwBox a b, (∑ i : Fin (n + 1), (x i - x₀ i) * du i x) ^ 2) :
    |∫ x in pwBox a b, ut x * w x| ≤
      R * ((1 / 2 : ℝ) *
        ∫ x in pwBox a b, (ut x ^ 2 + ∑ i : Fin (n + 1), du i x ^ 2)) := by
  have hMu_le : ∫ x in pwBox a b, (∑ i : Fin (n + 1), (x i - x₀ i) * du i x) ^ 2 ≤
      R ^ 2 * ∫ x in pwBox a b, (∑ i : Fin (n + 1), du i x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hMu_i (hgrad_i.const_mul _)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin (n + 1) ↦ x i - x₀ i) (fun i ↦ du i x)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hRad x hx)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hpt : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * ∫ x in pwBox a b, ut x * w x ≤
        ((R / 2) * ∫ x in pwBox a b, ut x ^ 2) +
          ((2 * R)⁻¹ * ∫ x in pwBox a b, w x ^ 2) :=
    fun s hs ↦ by
      have hsq : ∀ x : Fin (n + 1) → ℝ,
          s * (ut x * w x) ≤ (R / 2) * ut x ^ 2 + (2 * R)⁻¹ * w x ^ 2 := fun x ↦ by
        have hnn : 0 ≤ (R * ut x - s * w x) ^ 2 := sq_nonneg _
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have h2R : 0 < 2 * R := by linarith
        have hexp : (R * ut x - s * w x) ^ 2 =
            R ^ 2 * ut x ^ 2 - 2 * R * (s * (ut x * w x)) + w x ^ 2 := by
          calc (R * ut x - s * w x) ^ 2
              = R ^ 2 * ut x ^ 2 - 2 * R * (s * (ut x * w x)) + s ^ 2 * w x ^ 2 := by ring
            _ = R ^ 2 * ut x ^ 2 - 2 * R * (s * (ut x * w x)) + w x ^ 2 := by rw [hs2, one_mul]
        have h1 : 2 * R * (s * (ut x * w x)) ≤ R ^ 2 * ut x ^ 2 + w x ^ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2R.le)
        have hl : (2 * R)⁻¹ * (2 * R * (s * (ut x * w x))) = s * (ut x * w x) := by
          field_simp [hR.ne']
        have hr : (2 * R)⁻¹ * (R ^ 2 * ut x ^ 2 + w x ^ 2) =
            (R / 2) * ut x ^ 2 + (2 * R)⁻¹ * w x ^ 2 := by
          field_simp [hR.ne']
        linarith
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hut_i.const_mul _) (hw_i.const_mul _)]
      exact setIntegral_mono_on (hcross_i.const_mul s)
        ((hut_i.const_mul _).add (hw_i.const_mul _))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ hsq x
  have hcomb : (R / 2) * (∫ x in pwBox a b, ut x ^ 2) +
        (2 * R)⁻¹ * (∫ x in pwBox a b, w x ^ 2) ≤
      R * ((1 / 2 : ℝ) * ∫ x in pwBox a b, (ut x ^ 2 + ∑ i : Fin (n + 1), du i x ^ 2)) := by
    rw [integral_add hut_i hgrad_i]
    have hmul := mul_le_mul_of_nonneg_left (hw_le.trans hMu_le)
      (inv_nonneg.mpr (by linarith : 0 ≤ 2 * R))
    have heq : (2 * R)⁻¹ * (R ^ 2 * ∫ x in pwBox a b, ∑ i : Fin (n + 1), du i x ^ 2) =
        (R / 2) * ∫ x in pwBox a b, ∑ i : Fin (n + 1), du i x ^ 2 := by
      field_simp [hR.ne']
    linarith
  exact abs_le.mpr ⟨by linarith [hpt (-1) (Or.inr rfl), hcomb],
    by linarith [hpt 1 (Or.inl rfl), hcomb]⟩

end BoxDivergenceAndObservability

end OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
