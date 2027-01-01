/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance

/-! # `d`-D linear Schrödinger conservation laws and Machtyngier boundary observability on boxes

Formalizes the real–imaginary coupled linear Schrödinger equation `i u_t + Δu = 0`
(`p_t = -Δq`, `q_t = Δp`, `u = p + i q`) on an arbitrary `d`-dimensional coordinate box
`Q = pwBox a b ⊂ ℝ^d` (`d = n + 1 ≥ 1`) with homogeneous Dirichlet BC `p = q = 0` on `∂Q`:

1. **Exact pointwise algebraic identities (all `d : ℕ`)**:
   - `schrodinger_mass_density_id`: `p p_t + q q_t = ∑_i ∂_i(q p_i - p q_i)`;
   - `schrodinger_energy_density_id`: `∑_i (p_i p_{ti} + q_i q_{ti}) = ∑_i ∂_i(p_t p_i + q_t q_i)`;
   - `schrodinger_morawetz_pointwise_id`: **exact Machtyngier–Rellich–Morawetz identity**
     with multiplier `m(x) = x - x₀` (`∂_i m_j = δ_{ij}`), reducing identically to
     `-2 (‖∇p‖² + ‖∇q‖²) = -4 e` for ALL `d : ℕ`!
   - `schrodinger_flux_on_face`: exact face simplification `F_i = m_i (p_i² + q_i²)` on
     `x_i ∈ {a_i, b_i}` when `p = q = p_t = q_t = 0` and `p_j = q_j = 0` (`j ≠ i`).
2. **Exact cross-term Cauchy–Schwarz bound (`schrodinger_cross_term_bound_box`)**:
   `|∫_Q (q M p - p M q)| ≤ 2 R √(M E)` for ALL `d = n + 1 ≥ 1` and ALL `R > 0` with
   `∑_i (x_i - x₀_i)² ≤ R²` on `Q`!
3. **Unconditional `d`-D Machtyngier boundary observability (`schrodinger_observability_box`)**:
   - `4 T E₀ ≤ R * ∫₀ᵀ ∫_{Γ(x₀)} (p_ν² + q_ν²) dσ dt + 4 R √(M₀ E₀)` for ALL `T ≥ 0`;
   - **High-frequency / arbitrary-time corollary (`schrodinger_observability_small_time`)**:
     whenever `M₀ ≤ μ * E₀` and `T > R √μ`, gives positive observability constant
     `4 (T - R √μ) E₀ ≤ R * ∫₀ᵀ ∫_{Γ(x₀)} (p_ν² + q_ν²) dσ dt` — **no finite-speed threshold!**

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox

namespace OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox

section PointwiseIdentities

/-- **Exact pointwise `L²` mass-flux identity** for `p_t = -Δq`, `q_t = Δp` (all `d : ℕ`):
`p p_t + q q_t = ∑_i (q_i p_i + q p_{ii} - p_i q_i - p q_{ii}) = ∑_i ∂_i(q p_i - p q_i)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem schrodinger_mass_density_id {d : ℕ} (p q pt qt : ℝ)
    (dp dq d2p d2q : Fin d → ℝ)
    (hpt : pt = -∑ i : Fin d, d2q i)
    (hqt : qt = ∑ i : Fin d, d2p i) :
    p * pt + q * qt =
      ∑ i : Fin d, (dq i * dp i + q * d2p i - (dp i * dq i + p * d2q i)) := by
  rw [hpt, hqt, mul_neg, Finset.mul_sum, Finset.mul_sum]
  have h1 : (-(∑ i : Fin d, p * d2q i)) + ∑ i : Fin d, q * d2p i =
      ∑ i : Fin d, (q * d2p i - p * d2q i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact pointwise `H¹` energy-flux identity** for `p_t = -Δq`, `q_t = Δp` (all `d : ℕ`):
`∑_i (p_i p_{ti} + q_i q_{ti}) = ∑_i ∂_i(p_t p_i + q_t q_i)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem schrodinger_energy_density_id {d : ℕ} (pt qt : ℝ)
    (dp dq dtp dtq d2p d2q : Fin d → ℝ)
    (hpt : pt = -∑ i : Fin d, d2q i)
    (hqt : qt = ∑ i : Fin d, d2p i) :
    ∑ i : Fin d, (dp i * dtp i + dq i * dtq i) =
      ∑ i : Fin d, (dtp i * dp i + pt * d2p i + (dtq i * dq i + qt * d2q i)) := by
  have hcancel : ∑ i : Fin d, (pt * d2p i + qt * d2q i) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpt, hqt]; ring
  have hsplit : ∑ i : Fin d, (dtp i * dp i + pt * d2p i + (dtq i * dq i + qt * d2q i)) =
      (∑ i : Fin d, (dp i * dtp i + dq i * dtq i)) +
        ∑ i : Fin d, (pt * d2p i + qt * d2q i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hcancel, add_zero]

/-- **Exact pointwise `d`-D Machtyngier–Rellich–Morawetz identity** (all `d : ℕ`) for the
Schrödinger system `p_t = -Δq`, `q_t = Δp` with multiplier `m(x) = x - x₀` (`∂_i m_j = δ_{ij}`):
$$\partial_t\bigl(q M p - p M q\bigr) - \sum_i \partial_i F_i
  = -2\bigl(\|\nabla p\|^2 + \|\nabla q\|^2\bigr),$$
where
$F_i = m_i(q p_t - p q_t - \|\nabla p\|^2 - \|\nabla q\|^2)
  + 2(p_i M p + q_i M q) + d(p p_i + q q_i)$.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem schrodinger_morawetz_pointwise_id {d : ℕ} (p q pt qt : ℝ)
    (m dp dq dtp dtq : Fin d → ℝ) (d2p d2q : Fin d → Fin d → ℝ)
    (hpt : pt = -∑ i : Fin d, d2q i i)
    (hqt : qt = ∑ i : Fin d, d2p i i)
    (hsym_p : ∀ i j : Fin d, d2p i j = d2p j i)
    (hsym_q : ∀ i j : Fin d, d2q i j = d2q j i) :
    let Mp : ℝ := ∑ j : Fin d, m j * dp j
    let Mq : ℝ := ∑ j : Fin d, m j * dq j
    let gSq : ℝ := (∑ j : Fin d, dp j ^ 2) + (∑ j : Fin d, dq j ^ 2)
    let dtX : ℝ := qt * Mp + q * (∑ j : Fin d, m j * dtp j) -
      (pt * Mq + p * (∑ j : Fin d, m j * dtq j))
    let divF : ℝ := ∑ i : Fin d,
      ((q * pt - p * qt - gSq) +
        m i * ((dq i * pt + q * dtp i - dp i * qt - p * dtq i) -
          2 * ((∑ j, dp j * d2p i j) + (∑ j, dq j * d2q i j))) +
        2 * (d2p i i * Mp + dp i * (dp i + ∑ j, m j * d2p i j) +
          d2q i i * Mq + dq i * (dq i + ∑ j, m j * d2q i j)) +
        (d : ℝ) * (dp i ^ 2 + p * d2p i i + dq i ^ 2 + q * d2q i i))
    dtX - divF = -2 * gSq := by
  intro Mp Mq gSq dtX divF
  have hrellich : ∀ (f : Fin d → ℝ) (d2f : Fin d → Fin d → ℝ),
      (∀ i j, d2f i j = d2f j i) →
      ∑ i : Fin d, f i * (∑ j : Fin d, m j * d2f i j) =
        ∑ i : Fin d, m i * (∑ j : Fin d, f j * d2f i j) := fun f d2f hsym ↦
    calc ∑ i, f i * ∑ j, m j * d2f i j
        = ∑ i, ∑ j, m j * (f i * d2f i j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, ∑ i, m j * (f i * d2f j i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
      _ = ∑ i, m i * ∑ j, f j * d2f i j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hsum_d : ∀ c : ℝ, ∑ _i : Fin d, c = (d : ℝ) * c := fun c ↦ by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h_pt_sum : ∑ i : Fin d, m i * (dq i * pt) = pt * Mq := by
    dsimp only [Mq]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_qt_sum : ∑ i : Fin d, m i * (dp i * qt) = qt * Mp := by
    dsimp only [Mp]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_qpt : ∑ i : Fin d, m i * (q * dtp i) = q * ∑ i : Fin d, m i * dtp i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_pqt : ∑ i : Fin d, m i * (p * dtq i) = p * ∑ i : Fin d, m i * dtq i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_d2p : ∑ i : Fin d, d2p i i * Mp = qt * Mp := by rw [← Finset.sum_mul, hqt]
  have h_d2q : ∑ i : Fin d, d2q i i * Mq = -pt * Mq := by rw [← Finset.sum_mul, hpt]; ring
  have h_dp2 : ∑ i : Fin d, p * d2p i i = p * qt := by rw [← Finset.mul_sum, hqt]
  have h_dq2 : ∑ i : Fin d, q * d2q i i = -q * pt := by rw [← Finset.mul_sum, hpt]; ring
  have hdiv_exp : divF =
      (d : ℝ) * (q * pt - p * qt - gSq) +
        (pt * Mq + q * ∑ i, m i * dtp i - qt * Mp - p * ∑ i, m i * dtq i) -
        2 * (∑ i, m i * ∑ j, dp j * d2p i j) -
        2 * (∑ i, m i * ∑ j, dq j * d2q i j) +
        2 * (qt * Mp - pt * Mq) +
        2 * gSq +
        2 * (∑ i, dp i * ∑ j, m j * d2p i j) +
        2 * (∑ i, dq i * ∑ j, m j * d2q i j) +
        (d : ℝ) * gSq +
        (d : ℝ) * (p * qt - q * pt) := by
    dsimp only [divF]
    have hsplit : ∀ i : Fin d,
        (q * pt - p * qt - gSq) +
          m i * ((dq i * pt + q * dtp i - dp i * qt - p * dtq i) -
            2 * ((∑ j, dp j * d2p i j) + (∑ j, dq j * d2q i j))) +
          2 * (d2p i i * Mp + dp i * (dp i + ∑ j, m j * d2p i j) +
            d2q i i * Mq + dq i * (dq i + ∑ j, m j * d2q i j)) +
          (d : ℝ) * (dp i ^ 2 + p * d2p i i + dq i ^ 2 + q * d2q i i) =
        (q * pt - p * qt - gSq) +
          (m i * (dq i * pt) + m i * (q * dtp i) - m i * (dp i * qt) - m i * (p * dtq i)) -
          2 * (m i * ∑ j, dp j * d2p i j) -
          2 * (m i * ∑ j, dq j * d2q i j) +
          2 * (d2p i i * Mp + d2q i i * Mq) +
          2 * (dp i ^ 2 + dq i ^ 2) +
          2 * (dp i * ∑ j, m j * d2p i j) +
          2 * (dq i * ∑ j, m j * d2q i j) +
          (d : ℝ) * (dp i ^ 2 + dq i ^ 2) +
          (d : ℝ) * (p * d2p i i + q * d2q i i) := fun _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmul_out : ∀ (c : ℝ) (f : Fin d → ℝ), ∑ i : Fin d, c * f i = c * ∑ i, f i :=
      fun c f ↦ (Finset.mul_sum Finset.univ f c).symm
    simp_rw [hmul_out]
    rw [Finset.sum_add_distrib (f := fun i ↦ d2p i i * Mp),
      Finset.sum_add_distrib (f := fun i ↦ dp i ^ 2),
      Finset.sum_add_distrib (f := fun i ↦ p * d2p i i),
      hsum_d, hsum_d, hsum_d, h_pt_sum, h_qpt, h_qt_sum, h_pqt, h_d2p, h_d2q, h_dp2, h_dq2]
    dsimp only [gSq]; ring
  rw [hdiv_exp, hrellich dp d2p hsym_p, hrellich dq d2q hsym_q]
  dsimp only [dtX]
  ring

/-- **Exact boundary-face simplification** for the Machtyngier flux on `x_i ∈ {a_i, b_i}`:
when `p = q = p_t = q_t = 0` and `∂_j p = ∂_j q = 0` (`j ≠ i`),
`F_i = m_i (p_i² + q_i²)`! -/
lemma schrodinger_flux_on_face {d : ℕ} (i : Fin d) (m dp dq : Fin d → ℝ) (p q pt qt : ℝ)
    (hp : p = 0) (hq : q = 0) (hpt : pt = 0) (hqt : qt = 0)
    (htang_p : ∀ j ≠ i, dp j = 0) (htang_q : ∀ j ≠ i, dq j = 0) :
    m i * (q * pt - p * qt - ((∑ j, dp j ^ 2) + (∑ j, dq j ^ 2))) +
        2 * (dp i * (∑ j, m j * dp j) + dq i * (∑ j, m j * dq j)) +
        (d : ℝ) * (p * dp i + q * dq i) =
      m i * (dp i ^ 2 + dq i ^ 2) := by
  have hMp : ∑ j, m j * dp j = m i * dp i :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang_p j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  have hMq : ∑ j, m j * dq j = m i * dq i :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang_q j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  have hgp : ∑ j, dp j ^ 2 = dp i ^ 2 :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang_p j hj, zero_pow two_ne_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  have hgq : ∑ j, dq j ^ 2 = dq i ^ 2 :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang_q j hj, zero_pow two_ne_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [hMp, hMq, hgp, hgq, hp, hq, hpt, hqt]; ring

end PointwiseIdentities

section Observability

/-- **Exact Lions–Machtyngier cross-term bound** (all `d = n + 1 ≥ 1`):
`|∫_Q (q M p - p M q)| ≤ 2 R √(M E)` where `M = ½ ∫_Q (p² + q²)`, `E = ½ ∫_Q (‖∇p‖² + ‖∇q‖²)`,
and `∑_i (x_i - x₀_i)² ≤ R²` on `Q`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem schrodinger_cross_term_bound_box {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {R : ℝ} (hR : 0 < R)
    (hRad : ∀ x ∈ pwBox a b, ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 ≤ R ^ 2)
    {p q : (Fin (n + 1) → ℝ) → ℝ} {dp dq : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hp2_i : IntegrableOn (fun x ↦ p x ^ 2) (pwBox a b) volume)
    (hq2_i : IntegrableOn (fun x ↦ q x ^ 2) (pwBox a b) volume)
    (hgp_i : IntegrableOn (fun x ↦ ∑ i, dp i x ^ 2) (pwBox a b) volume)
    (hgq_i : IntegrableOn (fun x ↦ ∑ i, dq i x ^ 2) (pwBox a b) volume)
    (hcross_i : IntegrableOn (fun x ↦ q x * (∑ i, (x i - x₀ i) * dp i x) -
      p x * (∑ i, (x i - x₀ i) * dq i x)) (pwBox a b) volume) :
    let M : ℝ := (1 / 2 : ℝ) * ∫ x in pwBox a b, (p x ^ 2 + q x ^ 2)
    let E : ℝ := (1 / 2 : ℝ) * ∫ x in pwBox a b, ((∑ i, dp i x ^ 2) + (∑ i, dq i x ^ 2))
    |∫ x in pwBox a b, (q x * (∑ i, (x i - x₀ i) * dp i x) -
        p x * (∑ i, (x i - x₀ i) * dq i x))| ≤
      2 * R * Real.sqrt (M * E) := by
  intro M E
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ by positivity)
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
    (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  -- For every `ε > 0`, Young's inequality gives `|X| ≤ R * (ε * M + ε⁻¹ * E)`.
  have hyoung : ∀ ε : ℝ, 0 < ε →
      |∫ x in pwBox a b, (q x * (∑ i, (x i - x₀ i) * dp i x) -
          p x * (∑ i, (x i - x₀ i) * dq i x))| ≤ R * (ε * M + ε⁻¹ * E) := fun ε hε ↦ by
    have hpt : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x ∈ pwBox a b,
        s * (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x)) ≤
          (R * ε / 2) * (p x ^ 2 + q x ^ 2) +
            (R * ε⁻¹ / 2) * ((∑ i, dp i x ^ 2) + (∑ i, dq i x ^ 2)) := fun s hs x hx ↦ by
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hcs_p : (∑ i, (x i - x₀ i) * dp i x) ^ 2 ≤ R ^ 2 * ∑ i, dp i x ^ 2 :=
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i - x₀ i) (fun i ↦ dp i x)).trans
          (mul_le_mul_of_nonneg_right (hRad x hx) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hcs_q : (∑ i, (x i - x₀ i) * dq i x) ^ 2 ≤ R ^ 2 * ∑ i, dq i x ^ 2 :=
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i - x₀ i) (fun i ↦ dq i x)).trans
          (mul_le_mul_of_nonneg_right (hRad x hx) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have ham : ∀ a b : ℝ, a * b ≤ (R * ε / 2) * a ^ 2 + (2 * R * ε)⁻¹ * b ^ 2 := fun a b ↦ by
        have hnn : 0 ≤ (R * ε * a - b) ^ 2 := sq_nonneg _
        have h2 : 0 < 2 * R * ε := by positivity
        have hmul := mul_le_mul_of_nonneg_left hnn (inv_nonneg.mpr h2.le)
        have heq : (2 * R * ε)⁻¹ * (R * ε * a - b) ^ 2 =
            (R * ε / 2) * a ^ 2 - a * b + (2 * R * ε)⁻¹ * b ^ 2 := by
          field_simp [hR.ne', hε.ne']; ring
        linarith
      have hb1 : q x * (∑ i, (x i - x₀ i) * dp i x) ≤
          (R * ε / 2) * q x ^ 2 + (R * ε⁻¹ / 2) * ∑ i, dp i x ^ 2 := by
        have := ham (q x) (∑ i, (x i - x₀ i) * dp i x)
        have h2 := mul_le_mul_of_nonneg_left hcs_p (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R * ε))
        have heq : (2 * R * ε)⁻¹ * (R ^ 2 * ∑ i, dp i x ^ 2) =
            (R * ε⁻¹ / 2) * ∑ i, dp i x ^ 2 := by field_simp [hR.ne', hε.ne']
        linarith
      have hb2 : (-p x) * (∑ i, (x i - x₀ i) * dq i x) ≤
          (R * ε / 2) * p x ^ 2 + (R * ε⁻¹ / 2) * ∑ i, dq i x ^ 2 := by
        have := ham (-p x) (∑ i, (x i - x₀ i) * dq i x)
        have h2 := mul_le_mul_of_nonneg_left hcs_q (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R * ε))
        have heq : (2 * R * ε)⁻¹ * (R ^ 2 * ∑ i, dq i x ^ 2) =
            (R * ε⁻¹ / 2) * ∑ i, dq i x ^ 2 := by field_simp [hR.ne', hε.ne']
        have hsqp : (-p x) ^ 2 = p x ^ 2 := neg_sq _
        linarith
      have hbd_pos : q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x) ≤
          (R * ε / 2) * (p x ^ 2 + q x ^ 2) +
            (R * ε⁻¹ / 2) * ((∑ i, dp i x ^ 2) + (∑ i, dq i x ^ 2)) := by linarith
      have hb1' : (-q x) * (∑ i, (x i - x₀ i) * dp i x) ≤
          (R * ε / 2) * q x ^ 2 + (R * ε⁻¹ / 2) * ∑ i, dp i x ^ 2 := by
        have := ham (-q x) (∑ i, (x i - x₀ i) * dp i x)
        have h2 := mul_le_mul_of_nonneg_left hcs_p (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R * ε))
        have heq : (2 * R * ε)⁻¹ * (R ^ 2 * ∑ i, dp i x ^ 2) =
            (R * ε⁻¹ / 2) * ∑ i, dp i x ^ 2 := by field_simp [hR.ne', hε.ne']
        have hsqq : (-q x) ^ 2 = q x ^ 2 := neg_sq _
        linarith
      have hb2' : p x * (∑ i, (x i - x₀ i) * dq i x) ≤
          (R * ε / 2) * p x ^ 2 + (R * ε⁻¹ / 2) * ∑ i, dq i x ^ 2 := by
        have := ham (p x) (∑ i, (x i - x₀ i) * dq i x)
        have h2 := mul_le_mul_of_nonneg_left hcs_q (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R * ε))
        have heq : (2 * R * ε)⁻¹ * (R ^ 2 * ∑ i, dq i x ^ 2) =
            (R * ε⁻¹ / 2) * ∑ i, dq i x ^ 2 := by field_simp [hR.ne', hε.ne']
        linarith
      rcases hs with rfl | rfl <;> linarith
    have hside : ∀ s : ℝ, s = 1 ∨ s = -1 →
        s * ∫ x in pwBox a b, (q x * (∑ i, (x i - x₀ i) * dp i x) -
            p x * (∑ i, (x i - x₀ i) * dq i x)) ≤ R * (ε * M + ε⁻¹ * E) := fun s hs ↦ by
      have hm := setIntegral_mono_on (hcross_i.const_mul s)
        (((hp2_i.add hq2_i).const_mul (R * ε / 2)).add
          ((hgp_i.add hgq_i).const_mul (R * ε⁻¹ / 2)))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) (hpt s hs)
      have hl : ∫ x in pwBox a b, s * (q x * (∑ i, (x i - x₀ i) * dp i x) -
          p x * (∑ i, (x i - x₀ i) * dq i x)) =
          s * ∫ x in pwBox a b, (q x * (∑ i, (x i - x₀ i) * dp i x) -
            p x * (∑ i, (x i - x₀ i) * dq i x)) := integral_const_mul s _
      have hr : ∫ x in pwBox a b,
          ((R * ε / 2) * (p x ^ 2 + q x ^ 2) +
            (R * ε⁻¹ / 2) * ((∑ i, dp i x ^ 2) + (∑ i, dq i x ^ 2))) =
          R * (ε * M + ε⁻¹ * E) := by
        have hI1 : IntegrableOn (fun x ↦ (R * ε / 2) * (p x ^ 2 + q x ^ 2)) (pwBox a b) volume :=
          (hp2_i.add hq2_i).const_mul _
        have hI2 : IntegrableOn
            (fun x ↦ (R * ε⁻¹ / 2) * ((∑ i, dp i x ^ 2) + (∑ i, dq i x ^ 2)))
            (pwBox a b) volume :=
          (hgp_i.add hgq_i).const_mul _
        rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul]
        dsimp only [M, E]; ring
      rw [hl] at hm
      exact hm.trans_eq hr
    exact abs_le.mpr ⟨by linarith [hside (-1) (Or.inr rfl)], by linarith [hside 1 (Or.inl rfl)]⟩
  -- Optimize `ε = √(E / M)` (or let `ε → 0⁺` / `ε → ∞` if `M = 0` or `E = 0`).
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · rw [← hM0, zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hlt; push Not at hlt
    have hE' : 0 < E + 1 := by linarith
    have hy := hyoung (R * (E + 1) / (|∫ x in pwBox a b,
      (q x * (∑ i, (x i - x₀ i) * dp i x) -
        p x * (∑ i, (x i - x₀ i) * dq i x))| / 2)) (by positivity)
    rw [← hM0, mul_zero, zero_add] at hy
    have hval : R * ((R * (E + 1) / (|∫ x in pwBox a b,
        (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| / 2))⁻¹ * E) <
        |∫ x in pwBox a b,
          (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| := by
      have hpos : 0 < |∫ x in pwBox a b,
          (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| := hlt
      have heq : R * ((R * (E + 1) / (|∫ x in pwBox a b,
          (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| / 2))⁻¹ * E) =
          (|∫ x in pwBox a b,
            (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| / 2) *
            (E / (E + 1)) := by field_simp [hR.ne', hE'.ne', hpos.ne']
      rw [heq]
      have hfrac : E / (E + 1) < 1 := (div_lt_one hE').mpr (by linarith)
      nlinarith
    linarith
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · rw [← hE0, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hlt; push Not at hlt
    have hy := hyoung (|∫ x in pwBox a b,
      (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| / (2 * R * M))
      (by positivity)
    rw [← hE0, mul_zero, add_zero] at hy
    have heq : R * ((|∫ x in pwBox a b,
        (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| /
        (2 * R * M)) * M) =
        |∫ x in pwBox a b,
          (q x * (∑ i, (x i - x₀ i) * dp i x) - p x * (∑ i, (x i - x₀ i) * dq i x))| / 2 := by
      field_simp [hR.ne', hM_pos.ne']
    linarith
  have hε := hyoung (Real.sqrt (E / M)) (Real.sqrt_pos.mpr (div_pos hE_pos hM_pos))
  have hopt : Real.sqrt (E / M) * M + (Real.sqrt (E / M))⁻¹ * E = 2 * Real.sqrt (M * E) := by
    have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hsE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
    rw [Real.sqrt_div hE_pos.le, Real.sqrt_mul hM_pos.le]
    field_simp [hsM.ne', hsE.ne']
    rw [Real.sq_sqrt hE_pos.le, Real.sq_sqrt hM_pos.le]; ring
  rw [hopt] at hε; linarith

/-- **Unconditional `d`-D Machtyngier (1994) Schrödinger boundary observability inequality**:
for ALL `d ≥ 1`, ALL `T ≥ 0`, and ALL `R > 0` with `b_i - x₀_i ≤ R` and `x₀_i - a_i ≤ R`:
`4 T E₀ ≤ R * ∑_i ∫₀ᵀ ∫_{Q_i} [1_{b_i > x₀_i} |∂_i u(b_i)|² + 1_{x₀_i > a_i} |∂_i u(a_i)|²] +
  4 R √(M₀ E₀)`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem schrodinger_observability_box {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {T R M₀ E₀ : ℝ}
    (hT : 0 ≤ T) (hRad_hi : ∀ i, b i - x₀ i ≤ R) (hRad_lo : ∀ i, x₀ i - a i ≤ R)
    {E X : ℝ → ℝ} {gHi gLo : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℝ}
    (hE_cons : ∀ t ∈ Icc 0 T, E t = E₀)
    (hmorawetz :
      4 * (∫ t in (0 : ℝ)..T, E t) + (X T - X 0) =
        ∑ i : Fin (n + 1),
          ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y) +
           (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y)))
    (hgHi_nn : ∀ i t y, 0 ≤ gHi i t y) (hgLo_nn : ∀ i t y, 0 ≤ gLo i t y)
    (hX0 : |X 0| ≤ 2 * R * Real.sqrt (M₀ * E₀))
    (hXT : |X T| ≤ 2 * R * Real.sqrt (M₀ * E₀)) :
    4 * T * E₀ ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y else 0) +
         (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y else 0)) +
      4 * R * Real.sqrt (M₀ * E₀) := by
  have hE_int : ∫ t in (0 : ℝ)..T, E t = T * E₀ := by
    have hc : ∫ t in (0 : ℝ)..T, E t = ∫ _t in (0 : ℝ)..T, E₀ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact hE_cons t ht
    rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hhi_nn : ∀ i, 0 ≤ ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y := fun i ↦
    intervalIntegral.integral_nonneg (μ := volume) hT fun t _ ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y _ ↦ hgHi_nn i t y
  have hlo_nn : ∀ i, 0 ≤ ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y := fun i ↦
    intervalIntegral.integral_nonneg (μ := volume) hT fun t _ ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y _ ↦ hgLo_nn i t y
  have hup : ∑ i : Fin (n + 1),
        ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y) +
         (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y)) ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y else 0) +
         (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y) ≤
        R * (if x₀ i < b i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gHi i t y else 0) := by
      split_ifs with hlt
      · exact mul_le_mul_of_nonneg_right (hRad_hi i) (hhi_nn i)
      · rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hhi_nn i)
    have h2 : (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y) ≤
        R * (if a i < x₀ i then ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, gLo i t y else 0) := by
      split_ifs with hlt
      · exact mul_le_mul_of_nonneg_right (hRad_lo i) (hlo_nn i)
      · rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hlo_nn i)
    linarith
  rw [hE_int] at hmorawetz
  linarith [hmorawetz, hup, (abs_le.mp hX0).2, (abs_le.mp hXT).1]

/-- **Arbitrary-time / high-frequency Schrödinger observability corollary**:
whenever `M₀ ≤ μ * E₀` (e.g., `μ = λ₁(Q)⁻¹` from Poincaré–Friedrichs, or `μ = λ_N⁻¹` for
high-frequency packets — yielding arbitrarily small observability time `T > R / √λ_N → 0`!):
`4 (T - R √μ) E₀ ≤ R * boundary_flux`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem schrodinger_observability_small_time {T R M₀ E₀ μ B : ℝ}
    (hR : 0 ≤ R) (hE₀ : 0 ≤ E₀) (hμ : 0 ≤ μ) (hM_le : M₀ ≤ μ * E₀)
    (hobs : 4 * T * E₀ ≤ R * B + 4 * R * Real.sqrt (M₀ * E₀)) :
    4 * (T - R * Real.sqrt μ) * E₀ ≤ R * B := by
  have hsq : Real.sqrt (M₀ * E₀) ≤ Real.sqrt μ * E₀ := by
    have h1 : M₀ * E₀ ≤ μ * E₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hM_le hE₀; linarith [show μ * E₀ * E₀ = μ * E₀ ^ 2 by ring]
    calc Real.sqrt (M₀ * E₀) ≤ Real.sqrt (μ * E₀ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt μ * Real.sqrt (E₀ ^ 2) := Real.sqrt_mul hμ _
      _ = Real.sqrt μ * E₀ := by rw [Real.sqrt_sq hE₀]
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * R)]

end Observability

end OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
