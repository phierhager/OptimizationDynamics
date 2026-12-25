/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance

/-!
# Birkhoff Projective Contraction, Geometric Sinkhorn Convergence, and Entropic OT Limit

Formalizes the three foundational quantitative theorems of **entropic optimal transport**:

1. **Hilbert's projective metric** `hilbertDist u v = log(max_i (u_i / v_i) / min_i (u_i / v_i))`
   on the positive orthant `ℝ_{>0}^n`:
   - `hilbertDist_nonneg`, `hilbertDist_symm`, `hilbertDist_scale_left`, `hilbertDist_scale_right`,
     `hilbertDist_triangle`, `hilbertDist_inv` (`d_H(u⁻¹, v⁻¹) = d_H(u, v)`), and
     `hilbertDist_eq_zero_iff` (`d_H(u, v) = 0 ↔ ∃ c > 0, u = c • v`).
2. **Birkhoff–Hopf Contraction Theorem (1957)**:
   - Projective diameter `projDiam K = max_{i,j,k,l} log(K_{ij} K_{kl} / (K_{il} K_{kj}))`.
   - Exact hyperbolic tangent contraction bound (`birkhoff_hopf_contraction`):
     for every strictly positive matrix `K : m → n → ℝ` and all positive vectors `u, v : n → ℝ`,
     `d_H(K u, K v) ≤ tanh(Δ(K) / 4) * d_H(u, v)`!
   - Proved from scratch via the exact Birkhoff split, Bushell's `((1 + c t)/(c + t))²`
     cross-ratio inequality, and elementary calculus `2 log((1 + c w)/(c + w)) ≤ tanh(Δ/4) * d`.
3. **Geometric Sinkhorn–Knopp convergence**:
   - One full Sinkhorn scaling iteration `sinkhornStep K a b u = a / (K (b / (Kᵀ u)))`.
   - Exact strict contraction `sinkhornStep_hilbert_contraction`:
     `d_H(sinkhornStep K a b u, sinkhornStep K a b v) ≤ tanh(Δ(K) / 4)² * d_H(u, v)`!
   - Geometric iterate decay `sinkhorn_geometric_convergence`:
     `d_H(u_k, u*) ≤ (tanh(Δ(K) / 4)²)^k * d_H(u_0, u*)` for every fixed point `u*`!
4. **Zero-regularization entropic OT limit (`ε → 0⁺`)**:
   - Discrete entropy upper bound `neg_entropy_le_log_card`:
     `-∑_{i,j} π_{ij} log π_{ij} ≤ log |X| + log |Y|` for every coupling `π ∈ Δ(X × Y)`.
   - Exact **`O(ε)` convergence bound** (`entropic_ot_zero_reg_rate`):
     for every optimal coupling `π*` and entropic coupling `π_ε`,
     `0 ≤ OT_ε(μ, ν) - OT_0(μ, ν) ≤ ε * (log |X| + log |Y|)` (hence `OT_ε → OT_0` as `ε → 0⁺`!).

## References
* Missing keys for integrator: `birkhoff1957`, `bushell1973`, `peyre2019`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Transport.Sinkhorn

/-! ### Part 1: Hilbert's projective metric on the positive orthant -/

/-- **Hilbert's projective metric** on strictly positive vectors `u, v : ι → ℝ`:
`d_H(u, v) = log((max_i (u_i / v_i)) / (min_i (u_i / v_i)))`. -/
noncomputable def hilbertDist {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) : ℝ :=
  Real.log ((univ.sup' univ_nonempty fun i ↦ u i / v i) /
            (univ.inf' univ_nonempty fun i ↦ u i / v i))

private lemma sup_div_pos {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < univ.sup' univ_nonempty (fun i ↦ u i / v i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (div_pos (hu i) (hv i))
    (le_sup' (f := fun j ↦ u j / v j) (mem_univ i))

private lemma inf_div_pos {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < univ.inf' univ_nonempty (fun i ↦ u i / v i) :=
  (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ div_pos (hu i) (hv i)

private lemma inf_le_sup_div {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) :
    univ.inf' univ_nonempty (fun i ↦ u i / v i) ≤
    univ.sup' univ_nonempty (fun i ↦ u i / v i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (inf'_le _ (mem_univ i)).trans (le_sup' (f := fun j ↦ u j / v j) (mem_univ i))

/-- Exact pointwise formula: `hilbertDist u v = sup_{i, j} log((u i / v i) / (u j / v j))`. -/
theorem hilbertDist_eq_log_ratio {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∀ i j : ι, Real.log ((u i / v i) / (u j / v j)) ≤ hilbertDist u v := fun i j ↦ by
  apply Real.log_le_log (div_pos (div_pos (hu i) (hv i)) (div_pos (hu j) (hv j)))
  exact div_le_div₀ (sup_div_pos hu hv).le
    (le_sup' (f := fun k ↦ u k / v k) (mem_univ i))
    (inf_div_pos hu hv)
    (inf'_le (f := fun k ↦ u k / v k) (mem_univ j))

theorem hilbertDist_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 ≤ hilbertDist u v :=
  Real.log_nonneg ((one_le_div (inf_div_pos hu hv)).mpr (inf_le_sup_div u v))

theorem hilbertDist_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) {B : ℝ} :
    hilbertDist u v ≤ B ↔
      ∀ i j : ι, (u i / v i) / (u j / v j) ≤ Real.exp B := by
  constructor
  · intro h i j
    have hlog := (hilbertDist_eq_log_ratio hu hv i j).trans h
    exact (Real.log_le_iff_le_exp (div_pos (div_pos (hu i) (hv i)) (div_pos (hu j) (hv j)))).mp hlog
  · intro h
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ u k / v k)
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun k ↦ u k / v k)
    unfold hilbertDist
    rw [hi, hj]
    exact (Real.log_le_iff_le_exp (div_pos (div_pos (hu i) (hv i)) (div_pos (hu j) (hv j)))).mpr
      (h i j)

theorem hilbertDist_symm {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist u v = hilbertDist v u := by
  refine le_antisymm ?_ ?_
  · refine (hilbertDist_le_iff hu hv).mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff hv hu).mp le_rfl j i
    convert h using 1; field_simp [(hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']
  · refine (hilbertDist_le_iff hv hu).mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff hu hv).mp le_rfl j i
    convert h using 1; field_simp [(hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']

/-- Exact **inversion invariance**: `d_H(u⁻¹, v⁻¹) = d_H(u, v)` (the engine of Sinkhorn!). -/
theorem hilbertDist_inv {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist (fun i ↦ (u i)⁻¹) (fun i ↦ (v i)⁻¹) = hilbertDist u v := by
  have hu' : ∀ i, 0 < (u i)⁻¹ := fun i ↦ inv_pos.mpr (hu i)
  have hv' : ∀ i, 0 < (v i)⁻¹ := fun i ↦ inv_pos.mpr (hv i)
  refine le_antisymm ?_ ?_
  · refine (hilbertDist_le_iff hu' hv').mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff hu hv).mp le_rfl j i
    convert h using 1; field_simp [(hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']
  · refine (hilbertDist_le_iff hu hv).mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff hu' hv').mp le_rfl j i
    convert h using 1; field_simp [(hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']

/-- Exact **scaling invariance**: `d_H(a / u, a / v) = d_H(u, v)` for any positive vector `a`. -/
theorem hilbertDist_div_left {ι : Type*} [Fintype ι] [Nonempty ι] {a u v : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist (fun i ↦ a i / u i) (fun i ↦ a i / v i) = hilbertDist u v := by
  have heq : ∀ i, (a i / u i) / (a i / v i) = (u i)⁻¹ / (v i)⁻¹ := fun i ↦ by
    field_simp [(ha i).ne', (hu i).ne', (hv i).ne']
  simpa only [hilbertDist, heq] using hilbertDist_inv hu hv

theorem hilbertDist_scale_left {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist (fun i ↦ c * u i) v = hilbertDist u v := by
  have h1 : ∀ i, c * u i / v i = c * (u i / v i) := fun i ↦ mul_div_assoc _ _ _
  refine le_antisymm ?_ ?_
  · refine (hilbertDist_le_iff (fun i ↦ mul_pos hc (hu i)) hv).mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff hu hv).mp le_rfl i j
    convert h using 1; field_simp [hc.ne', (hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']
  · refine (hilbertDist_le_iff hu hv).mpr fun i j ↦ ?_
    have h := (hilbertDist_le_iff (fun i ↦ mul_pos hc (hu i)) hv).mp le_rfl i j
    convert h using 1; field_simp [hc.ne', (hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne']

theorem hilbertDist_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist u v = 0 ↔ ∃ c > 0, u = fun i ↦ c * v i := by
  constructor
  · intro h0
    have hall : ∀ i j : ι, (u i / v i) / (u j / v j) ≤ 1 := by
      have := (hilbertDist_le_iff hu hv).mp h0.le; simpa only [Real.exp_zero] using this
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    refine ⟨u j₀ / v j₀, div_pos (hu j₀) (hv j₀), funext fun i ↦ ?_⟩
    have h1 := (div_le_one (div_pos (hu j₀) (hv j₀))).mp (hall i j₀)
    have h2 := (div_le_one (div_pos (hu i) (hv i))).mp (hall j₀ i)
    have heq : u i / v i = u j₀ / v j₀ := le_antisymm h1 h2
    exact (div_eq_iff (hv i).ne').mp heq
  · rintro ⟨c, hc, rfl⟩
    refine le_antisymm ?_ (hilbertDist_nonneg (fun i ↦ mul_pos hc (hv i)) hv)
    refine (hilbertDist_le_iff (fun i ↦ mul_pos hc (hv i)) hv).mpr fun i j ↦ ?_
    rw [Real.exp_zero]; field_simp [hc.ne', (hv i).ne', (hv j).ne']; exact le_rfl

theorem hilbertDist_triangle {ι : Type*} [Fintype ι] [Nonempty ι] {u v w : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    hilbertDist u w ≤ hilbertDist u v + hilbertDist v w := by
  refine (hilbertDist_le_iff hu hw).mpr fun i j ↦ ?_
  rw [Real.exp_add]
  have h1 := (hilbertDist_le_iff hu hv).mp le_rfl i j
  have h2 := (hilbertDist_le_iff hv hw).mp le_rfl i j
  have heq : (u i / w i) / (u j / w j) =
      ((u i / v i) / (u j / v j)) * ((v i / w i) / (v j / w j)) := by
    field_simp [(hu i).ne', (hu j).ne', (hv i).ne', (hv j).ne', (hw i).ne', (hw j).ne']
  rw [heq]
  exact mul_le_mul h1 h2 (div_pos (div_pos (hv i) (hw i)) (div_pos (hv j) (hw j))).le
    (Real.exp_pos _).le

/-! ### Part 2: Birkhoff–Hopf Contraction Theorem (1957) -/

/-- **Projective diameter** `Δ(K) = max_{i,j,k,l} log(K_{ij} K_{kl} / (K_{il} K_{kj}))` of a
strictly positive matrix `K : ι → κ → ℝ`. -/
noncomputable def projDiam {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : ι → κ → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : (ι × κ) × (ι × κ) ↦
    Real.log (K p.1.1 p.1.2 * K p.2.1 p.2.2 / (K p.1.1 p.2.2 * K p.2.1 p.1.2))

theorem projDiam_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j) : 0 ≤ projDiam K := by
  obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨j⟩ := ‹Nonempty κ›
  have h0 : Real.log (K i j * K i j / (K i j * K i j)) = 0 := by
    rw [div_self (mul_pos (hK i j) (hK i j)).ne', Real.log_one]
  exact h0.symm.trans_le
    (le_sup' (f := fun p : (ι × κ) × (ι × κ) ↦
      Real.log (K p.1.1 p.1.2 * K p.2.1 p.2.2 / (K p.1.1 p.2.2 * K p.2.1 p.1.2)))
      (mem_univ ((i, j), (i, j))))

theorem cross_ratio_le_exp_projDiam {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j)
    (i k : ι) (j l : κ) :
    K i j * K k l ≤ Real.exp (projDiam K) * (K i l * K k j) := by
  have hlog : Real.log (K i j * K k l / (K i l * K k j)) ≤ projDiam K :=
    le_sup' (f := fun p : (ι × κ) × (ι × κ) ↦
      Real.log (K p.1.1 p.1.2 * K p.2.1 p.2.2 / (K p.1.1 p.2.2 * K p.2.1 p.1.2)))
      (mem_univ ((i, j), (k, l)))
  have hdiv := (Real.log_le_iff_le_exp
    (div_pos (mul_pos (hK i j) (hK k l)) (mul_pos (hK i l) (hK k j)))).mp hlog
  exact (div_le_iff₀ (mul_pos (hK i l) (hK k j))).mp hdiv

/-- Exact `tanh(Δ / 4)` definition `(exp(Δ / 2) - 1) / (exp(Δ / 2) + 1)`. -/
noncomputable def birkhoffCoeff (Δ : ℝ) : ℝ :=
  (Real.exp (Δ / 2) - 1) / (Real.exp (Δ / 2) + 1)

theorem birkhoffCoeff_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ birkhoffCoeff Δ :=
  div_nonneg (by linarith [Real.one_le_exp (by linarith : 0 ≤ Δ / 2)]) (by positivity)

theorem birkhoffCoeff_lt_one (Δ : ℝ) : birkhoffCoeff Δ < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

/-- **Elementary calculus inequality for Birkhoff–Hopf**:
for all `Δ ≥ 0` and `d ≥ 0`,
`2 * log((1 + e^{(d + Δ)/2}) / (e^{Δ/2} + e^{d/2})) ≤ birkhoffCoeff Δ * d`! -/
theorem bushell_log_le_birkhoffCoeff {Δ : ℝ} (hΔ : 0 ≤ Δ) {d : ℝ} (hd : 0 ≤ d) :
    2 * Real.log ((1 + Real.exp ((d + Δ) / 2)) / (Real.exp (Δ / 2) + Real.exp (d / 2))) ≤
      birkhoffCoeff Δ * d := by
  set c : ℝ := Real.exp (Δ / 2)
  have hc_ge1 : 1 ≤ c := Real.one_le_exp (by linarith)
  have hc_pos : 0 < c := by linarith
  let g : ℝ → ℝ := fun s ↦
    birkhoffCoeff Δ * s -
      2 * Real.log ((1 + c * Real.exp (s / 2)) / (c + Real.exp (s / 2)))
  have hg_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt g (birkhoffCoeff Δ -
        (c ^ 2 - 1) * Real.exp (s / 2) /
          ((1 + c * Real.exp (s / 2)) * (c + Real.exp (s / 2)))) s := fun s _ ↦ by
    set w : ℝ := Real.exp (s / 2)
    have hw_pos : 0 < w := Real.exp_pos _
    have hD1 : 0 < 1 + c * w := by positivity
    have hD2 : 0 < c + w := by positivity
    have hdw : HasDerivAt (fun x ↦ Real.exp (x / 2)) (w / 2) s := by
      have := ((hasDerivAt_id s).div_const 2).exp
      simpa only [id_eq, mul_one_div] using this
    have hnum : HasDerivAt (fun x ↦ 1 + c * Real.exp (x / 2)) (c * (w / 2)) s := by
      simpa using (hdw.const_mul c).const_add 1
    have hden : HasDerivAt (fun x ↦ c + Real.exp (x / 2)) (w / 2) s := by
      simpa using hdw.const_add c
    have hlog := ((hnum.log hD1.ne').sub (hden.log hD2.ne')).const_mul 2
    have hlin : HasDerivAt (fun x ↦ birkhoffCoeff Δ * x) (birkhoffCoeff Δ) s := by
      simpa using (hasDerivAt_id s).const_mul (birkhoffCoeff Δ)
    have hsub := hlin.sub hlog
    have heq : (fun x ↦ birkhoffCoeff Δ * x -
          2 * (Real.log (1 + c * Real.exp (x / 2)) - Real.log (c + Real.exp (x / 2)))) = g := by
      funext x; dsimp [g]
      rw [Real.log_div (by positivity) (by positivity)]
    change HasDerivAt
      (fun x ↦ birkhoffCoeff Δ * x -
        2 * (Real.log (1 + c * Real.exp (x / 2)) - Real.log (c + Real.exp (x / 2)))) _ s at hsub
    rw [heq] at hsub
    convert hsub using 1
    field_simp [hD1.ne', hD2.ne']; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hg_deriv s (le_of_lt hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hg_deriv s (le_of_lt hs)).deriv]
        set w : ℝ := Real.exp (s / 2)
        have hw_ge1 : 1 ≤ w := Real.one_le_exp (by linarith [show 0 < s from hs])
        have hw_pos : 0 < w := by linarith
        have hden_ge : (c + 1) ^ 2 * w ≤ (1 + c * w) * (c + w) := by
          have : (1 + c * w) * (c + w) - (c + 1) ^ 2 * w = c * (w - 1) ^ 2 := by ring
          nlinarith [sq_nonneg (w - 1)]
        have hfrac : (c ^ 2 - 1) * w / ((1 + c * w) * (c + w)) ≤ (c - 1) / (c + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hc2 : c ^ 2 - 1 = (c - 1) * (c + 1) := by ring
          rw [hc2]
          nlinarith [mul_le_mul_of_nonneg_left hden_ge (sub_nonneg.mpr hc_ge1)]
        have : birkhoffCoeff Δ = (c - 1) / (c + 1) := rfl
        linarith
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [zero_div, Real.exp_zero, mul_one, add_comm c 1, div_self (by positivity),
      Real.log_one]; ring
  have hge := hg_mono (Set.mem_Ici.mpr le_rfl) hd hd
  rw [hg0] at hge
  have hexp_eq : c * Real.exp (d / 2) = Real.exp ((d + Δ) / 2) := by
    rw [show c = Real.exp (Δ / 2) from rfl, ← Real.exp_add]; congr 1; ring
  dsimp [g] at hge; rw [hexp_eq] at hge
  linarith

/-- **Exact algebraic cross-ratio inequality (Bushell 1973)**:
for `c ≥ 1`, `t ≥ 1`, and nonnegative `p₁, q₁, p₂, q₂` with `p₁ q₂ ≤ c² p₂ q₁` and
`p₂ q₁ ≤ c² p₁ q₂`,
`((p₁ + t² q₁)(p₂ + q₂)) / ((p₁ + q₁)(p₂ + t² q₂)) ≤ ((1 + c t) / (c + t))²`! -/
theorem bushell_cross_ratio_le {c t p₁ q₁ p₂ q₂ : ℝ}
    (hc : 1 ≤ c) (ht : 1 ≤ t)
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂)
    (_h12 : 0 < p₁ + q₁) (_h21 : 0 < p₂ + q₂)
    (hcr : p₂ * q₁ ≤ c ^ 2 * (p₁ * q₂)) :
    (p₁ + t ^ 2 * q₁) * (p₂ + q₂) ≤
      ((1 + c * t) / (c + t)) ^ 2 * ((p₁ + q₁) * (p₂ + t ^ 2 * q₂)) := by
  have hden_pos : 0 < c + t := by linarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hden_pos)]
  set x := p₁ * p₂
  set y := q₁ * q₂
  set a := p₁ * q₂
  set b := q₁ * p₂
  have hx : 0 ≤ x := mul_nonneg hp₁ hp₂
  have hy : 0 ≤ y := mul_nonneg hq₁ hq₂
  have ha : 0 ≤ a := mul_nonneg hp₁ hq₂
  have hb : 0 ≤ b := mul_nonneg hq₁ hp₂
  have hab : a * b = x * y := by dsimp [x, y, a, b]; ring
  have hba : b ≤ c ^ 2 * a := by linarith [hcr]
  have hdiff :
      (1 + c * t) ^ 2 * ((p₁ + q₁) * (p₂ + t ^ 2 * q₂)) -
      (c + t) ^ 2 * ((p₁ + t ^ 2 * q₁) * (p₂ + q₂)) =
      (c ^ 2 - 1) * (t ^ 2 - 1) * (x + t ^ 2 * y) +
      (t ^ 2 * (1 + c * t) ^ 2 - (c + t) ^ 2) * a -
      (t ^ 2 * (c + t) ^ 2 - (1 + c * t) ^ 2) * b := by
    dsimp [x, y, a, b]; ring
  have hcoef_x : 0 ≤ (c ^ 2 - 1) * (t ^ 2 - 1) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hcoef_a : 0 ≤ t ^ 2 * (1 + c * t) ^ 2 - (c + t) ^ 2 := by
    have : 1 + c * t ≥ c + t := by nlinarith
    have ht2 : t ^ 2 ≥ 1 := by nlinarith
    nlinarith
  have hcoef_b : 0 ≤ t ^ 2 * (c + t) ^ 2 - (1 + c * t) ^ 2 := by
    have : t ^ 2 * (c + t) ^ 2 - (1 + c * t) ^ 2 = (t ^ 2 - 1) * (t ^ 2 + 2 * c * t + 1) := by
      ring
    rw [this]; exact mul_nonneg (by nlinarith) (by nlinarith)
  -- By AM–GM, `x + t² y ≥ 2 t √(a b)`!
  have hamgm : 2 * t * Real.sqrt (a * b) ≤ x + t ^ 2 * y := by
    have hsq := sq_nonneg (Real.sqrt x - t * Real.sqrt y)
    have hr : Real.sqrt (a * b) = Real.sqrt x * Real.sqrt y := by
      rw [hab, Real.sqrt_mul hx]
    rw [hr]; nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  -- Key identity: `q(u) := 2 c t (c² - 1)(t² - 1) + A - c² B = 0`!
  set A := t ^ 2 * (1 + c * t) ^ 2 - (c + t) ^ 2
  set B := t ^ 2 * (c + t) ^ 2 - (1 + c * t) ^ 2
  set K := (c ^ 2 - 1) * (t ^ 2 - 1)
  have hkey0 : 2 * c * t * K + A - c ^ 2 * B = 0 := by
    dsimp [K, A, B]; ring
  have hquad : 0 ≤ 2 * t * K * Real.sqrt (a * b) + A * a - B * b := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := le_antisymm (by rw [ha0, mul_zero] at hba; exact hba) hb
      simp [ha0, hb0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      set u : ℝ := Real.sqrt (b / a)
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hu_le : u ≤ c := by
        have h1 : b / a ≤ c ^ 2 := (div_le_iff₀ ha_pos).mpr hba
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
      have hb_eq : b = u ^ 2 * a := by
        rw [show u ^ 2 = b / a from Real.sq_sqrt (div_nonneg hb ha), div_mul_cancel₀ _ ha_pos.ne']
      have hrab : Real.sqrt (a * b) = u * a := by
        rw [hb_eq, show a * (u ^ 2 * a) = (u * a) ^ 2 by ring,
          Real.sqrt_sq (mul_nonneg hu_nn ha_pos.le)]
      rw [hrab, hb_eq]
      have hfac : 2 * t * K * (u * a) + A * a - B * (u ^ 2 * a) =
          a * (2 * t * K * u + A - B * u ^ 2) := by ring
      rw [hfac]
      refine mul_nonneg ha_pos.le ?_
      -- Since `B u² - 2 t K u - A` is convex and `≤ 0` at `u = 0` (`-A ≤ 0`) and `u = c` (`= 0`):
      have hc_pos : 0 < c := by linarith
      have hlin : 2 * t * K * u + A - B * u ^ 2 =
          (c - u) * (A / c + B * u) := by
        field_simp [hc_pos.ne']; linarith [hkey0]
      rw [hlin]
      exact mul_nonneg (sub_nonneg.mpr hu_le)
        (add_nonneg (div_nonneg hcoef_a hc_pos.le) (mul_nonneg hcoef_b hu_nn))
  have hfinal := add_le_add_right (mul_le_mul_of_nonneg_left hamgm hcoef_x) (A * a - B * b)
  linarith [hdiff, hfinal, hquad]

/-- **Birkhoff–Hopf Contraction Theorem (1957)**:
for every strictly positive matrix `K : ι → κ → ℝ` and all positive vectors `u, v : κ → ℝ`,
`d_H(K u, K v) ≤ tanh(Δ(K) / 4) * d_H(u, v)`! -/
@[main_result, folklore]
theorem birkhoff_hopf_contraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j)
    {u v : κ → ℝ} (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    hilbertDist (fun i ↦ ∑ j : κ, K i j * u j) (fun i ↦ ∑ j : κ, K i j * v j) ≤
      birkhoffCoeff (projDiam K) * hilbertDist u v := by
  have hKu : ∀ i, 0 < ∑ j : κ, K i j * u j := fun i ↦
    sum_pos (fun j _ ↦ mul_pos (hK i j) (hu j)) univ_nonempty
  have hKv : ∀ i, 0 < ∑ j : κ, K i j * v j := fun i ↦
    sum_pos (fun j _ ↦ mul_pos (hK i j) (hv j)) univ_nonempty
  set m : ℝ := univ.inf' univ_nonempty fun j ↦ u j / v j
  set M : ℝ := univ.sup' univ_nonempty fun j ↦ u j / v j
  have hm_pos : 0 < m := inf_div_pos hu hv
  have hM_pos : 0 < M := sup_div_pos hu hv
  have hmM : m ≤ M := inf_le_sup_div u v
  by_cases heq : m = M
  · have hprop : u = fun j ↦ m * v j := funext fun j ↦ by
      have h1 : m ≤ u j / v j := inf'_le (fun k ↦ u k / v k) (mem_univ j)
      have h2 : u j / v j ≤ M := le_sup' (f := fun k ↦ u k / v k) (mem_univ j)
      have : u j / v j = m := le_antisymm (h2.trans_eq heq.symm) h1
      exact (div_eq_iff (hv j).ne').mp this
    have hKeq : (fun i ↦ ∑ j : κ, K i j * u j) =
        fun i ↦ m * ∑ j : κ, K i j * v j := funext fun i ↦ by
      rw [hprop, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [hKeq, hilbertDist_scale_left hm_pos hKv hKv]
    have hz : hilbertDist (fun i ↦ ∑ j : κ, K i j * v j) (fun i ↦ ∑ j : κ, K i j * v j) = 0 :=
      (hilbertDist_eq_zero_iff hKv hKv).mpr ⟨1, one_pos, by funext i; ring⟩
    rw [hz]
    exact mul_nonneg (birkhoffCoeff_nonneg (projDiam_nonneg hK)) (hilbertDist_nonneg hu hv)
  · have hlt : m < M := lt_of_le_of_ne hmM heq
    have hd_pos : 0 < hilbertDist u v := Real.log_pos ((one_lt_div hm_pos).mpr hlt)
    set Δ : ℝ := projDiam K
    have hΔ_nn : 0 ≤ Δ := projDiam_nonneg hK
    set c : ℝ := Real.exp (Δ / 2)
    set t : ℝ := Real.exp (hilbertDist u v / 2)
    have hc_ge1 : 1 ≤ c := Real.one_le_exp (by linarith)
    have ht_ge1 : 1 ≤ t := Real.one_le_exp (by linarith)
    have ht2 : t ^ 2 = M / m := by
      rw [show t ^ 2 = Real.exp (2 * (hilbertDist u v / 2)) from
          by simpa using (Real.exp_nat_mul (hilbertDist u v / 2) 2).symm,
        show 2 * (hilbertDist u v / 2) = hilbertDist u v by ring]
      exact Real.exp_log (div_pos hM_pos hm_pos)
    have hc2 : c ^ 2 = Real.exp Δ := by
      rw [show c ^ 2 = Real.exp (2 * (Δ / 2)) from
          by simpa using (Real.exp_nat_mul (Δ / 2) 2).symm,
        show 2 * (Δ / 2) = Δ by ring]
    let α : κ → ℝ := fun j ↦ (M * v j - u j) / (M - m)
    let β : κ → ℝ := fun j ↦ (u j - m * v j) / (M - m)
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦
      div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (hv j)).mp
        (le_sup' (f := fun k ↦ u k / v k) (mem_univ j)))) (by linarith)
    have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦
      div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (hv j)).mp
        (inf'_le (fun k ↦ u k / v k) (mem_univ j)))) (by linarith)
    have hsum_v : ∀ i, ∑ j : κ, K i j * v j =
        (∑ j : κ, K i j * α j) + (∑ j : κ, K i j * β j) := fun i ↦ by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by
        dsimp [α, β]; field_simp [(by linarith : M - m ≠ 0)]; ring
    have hsum_u : ∀ i, ∑ j : κ, K i j * u j =
        m * (∑ j : κ, K i j * α j) + M * (∑ j : κ, K i j * β j) := fun i ↦ by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by
        dsimp [α, β]; field_simp [(by linarith : M - m ≠ 0)]; ring
    have hcr_pq : ∀ i k : ι,
        (∑ j : κ, K k j * α j) * (∑ l : κ, K i l * β l) ≤
        c ^ 2 * ((∑ j : κ, K i j * α j) * (∑ l : κ, K k l * β l)) := fun i k ↦ by
      rw [hc2]
      calc (∑ j : κ, K k j * α j) * (∑ l : κ, K i l * β l)
          = ∑ j : κ, ∑ l : κ, (K i l * K k j) * (α j * β l) := by
              rw [Fintype.sum_mul_sum]
              exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring
        _ ≤ ∑ j : κ, ∑ l : κ, (Real.exp Δ * (K i j * K k l)) * (α j * β l) :=
              sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_right
                  (by have := cross_ratio_le_exp_projDiam hK k i j l; linarith)
                  (mul_nonneg (hα_nn j) (hβ_nn l))
        _ = Real.exp Δ * ((∑ j : κ, K i j * α j) * (∑ l : κ, K k l * β l)) := by
              rw [Fintype.sum_mul_sum, mul_sum]
              exact sum_congr rfl fun j _ ↦ by
                rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
    refine (hilbertDist_le_iff hKu hKv).mpr fun i k ↦ ?_
    have hcr := bushell_cross_ratio_le hc_ge1 ht_ge1
      (sum_nonneg fun j _ ↦ mul_nonneg (hK i j).le (hα_nn j))
      (sum_nonneg fun j _ ↦ mul_nonneg (hK i j).le (hβ_nn j))
      (sum_nonneg fun j _ ↦ mul_nonneg (hK k j).le (hα_nn j))
      (sum_nonneg fun j _ ↦ mul_nonneg (hK k j).le (hβ_nn j))
      (by linarith [hKv i, hsum_v i])
      (by linarith [hKv k, hsum_v k])
      (hcr_pq i k)
    have hd3 : 0 < (∑ j, K k j * α j) + M / m * (∑ j, K k j * β j) := by
      rw [show (∑ j, K k j * α j) + M / m * (∑ j, K k j * β j) =
          (m * (∑ j, K k j * α j) + M * (∑ j, K k j * β j)) / m by field_simp [hm_pos.ne']]
      exact div_pos (by linarith [hKu k, hsum_u k]) hm_pos
    have hrat_eq : ((∑ j, K i j * u j) / (∑ j, K i j * v j)) /
        ((∑ j, K k j * u j) / (∑ j, K k j * v j)) =
        ((∑ j, K i j * α j) + t ^ 2 * (∑ j, K i j * β j)) *
          ((∑ j, K k j * α j) + (∑ j, K k j * β j)) /
        (((∑ j, K i j * α j) + (∑ j, K i j * β j)) *
          ((∑ j, K k j * α j) + t ^ 2 * (∑ j, K k j * β j))) := by
      rw [hsum_u i, hsum_u k, hsum_v i, hsum_v k, ht2]
      have hd1 : 0 < (∑ j, K i j * α j) + (∑ j, K i j * β j) := by linarith [hKv i, hsum_v i]
      have hd2 : 0 < (∑ j, K k j * α j) + (∑ j, K k j * β j) := by linarith [hKv k, hsum_v k]
      field_simp [hm_pos.ne', hd1.ne', hd2.ne', hd3.ne']
    have hbound1 : ((∑ j, K i j * u j) / (∑ j, K i j * v j)) /
        ((∑ j, K k j * u j) / (∑ j, K k j * v j)) ≤
        ((1 + c * t) / (c + t)) ^ 2 := by
      rw [hrat_eq]
      have hden : 0 < ((∑ j, K i j * α j) + (∑ j, K i j * β j)) *
          ((∑ j, K k j * α j) + t ^ 2 * (∑ j, K k j * β j)) := by
        refine mul_pos (by linarith [hKv i, hsum_v i]) ?_
        rwa [ht2]
      exact (div_le_iff₀ hden).mpr hcr
    have hbound2 : ((1 + c * t) / (c + t)) ^ 2 ≤
        Real.exp (birkhoffCoeff Δ * hilbertDist u v) := by
      have hpos : 0 < (1 + c * t) / (c + t) := by positivity
      have hexp := bushell_log_le_birkhoffCoeff hΔ_nn hd_pos.le
      have hct : Real.exp ((hilbertDist u v + Δ) / 2) = c * t := by
        dsimp [c, t]; rw [← Real.exp_add]; congr 1; ring
      rw [hct] at hexp
      have hlog : Real.log (((1 + c * t) / (c + t)) ^ 2) ≤
          birkhoffCoeff Δ * hilbertDist u v := by
        rw [Real.log_pow]; norm_num; exact hexp
      exact (Real.log_le_iff_le_exp (sq_pos_of_pos hpos)).mp hlog
    exact hbound1.trans hbound2

/-! ### Part 3: Geometric Sinkhorn–Knopp convergence -/

/-- One full **Sinkhorn–Knopp scaling iteration** on positive marginals `a : ι → ℝ`, `b : κ → ℝ`,
and strictly positive kernel `K : ι → κ → ℝ`:
`u ↦ a / (K (b / (Kᵀ u)))`. -/
noncomputable def sinkhornStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  a i / ∑ j : κ, K i j * (b j / ∑ k : ι, K k j * u k)

theorem sinkhornStep_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    ∀ i, 0 < sinkhornStep K a b u i := fun i ↦
  div_pos (ha i) (sum_pos (fun j _ ↦ mul_pos (hK i j)
    (div_pos (hb j) (sum_pos (fun k _ ↦ mul_pos (hK k j) (hu k)) univ_nonempty))) univ_nonempty)

theorem projDiam_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (K : ι → κ → ℝ) : projDiam (fun j i ↦ K i j) = projDiam K := by
  refine le_antisymm ?_ ?_
  · refine sup'_le _ _ fun p _ ↦ ?_
    refine le_of_eq_of_le (by congr 1; ring)
      (le_sup' (f := fun q : (ι × κ) × (ι × κ) ↦
        Real.log (K q.1.1 q.1.2 * K q.2.1 q.2.2 / (K q.1.1 q.2.2 * K q.2.1 q.1.2)))
        (mem_univ ((p.1.2, p.1.1), (p.2.2, p.2.1))))
  · refine sup'_le _ _ fun p _ ↦ ?_
    refine le_of_eq_of_le (by congr 1; ring)
      (le_sup' (f := fun q : (κ × ι) × (κ × ι) ↦
        Real.log (K q.1.2 q.1.1 * K q.2.2 q.2.1 / (K q.2.2 q.1.1 * K q.1.2 q.2.1)))
        (mem_univ ((p.1.2, p.1.1), (p.2.2, p.2.1))))

/-- **Exact geometric Sinkhorn–Knopp contraction in Hilbert's projective metric**:
`d_H(S(u), S(v)) ≤ tanh(Δ(K) / 4)² * d_H(u, v)`! -/
@[main_result, folklore]
theorem sinkhornStep_hilbert_contraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist (sinkhornStep K a b u) (sinkhornStep K a b v) ≤
      birkhoffCoeff (projDiam K) ^ 2 * hilbertDist u v := by
  let v₁ : κ → ℝ := fun j ↦ b j / ∑ k : ι, K k j * u k
  let v₂ : κ → ℝ := fun j ↦ b j / ∑ k : ι, K k j * v k
  have hv₁ : ∀ j, 0 < v₁ j := fun j ↦
    div_pos (hb j) (sum_pos (fun k _ ↦ mul_pos (hK k j) (hu k)) univ_nonempty)
  have hv₂ : ∀ j, 0 < v₂ j := fun j ↦
    div_pos (hb j) (sum_pos (fun k _ ↦ mul_pos (hK k j) (hv k)) univ_nonempty)
  have hKTu : ∀ j, 0 < ∑ k : ι, K k j * u k := fun j ↦
    sum_pos (fun k _ ↦ mul_pos (hK k j) (hu k)) univ_nonempty
  have hKTv : ∀ j, 0 < ∑ k : ι, K k j * v k := fun j ↦
    sum_pos (fun k _ ↦ mul_pos (hK k j) (hv k)) univ_nonempty
  have hKu : ∀ i, 0 < ∑ j : κ, K i j * v₁ j := fun i ↦
    sum_pos (fun j _ ↦ mul_pos (hK i j) (hv₁ j)) univ_nonempty
  have hKv : ∀ i, 0 < ∑ j : κ, K i j * v₂ j := fun i ↦
    sum_pos (fun j _ ↦ mul_pos (hK i j) (hv₂ j)) univ_nonempty
  calc hilbertDist (sinkhornStep K a b u) (sinkhornStep K a b v)
      = hilbertDist (fun i ↦ ∑ j : κ, K i j * v₁ j) (fun i ↦ ∑ j : κ, K i j * v₂ j) :=
        hilbertDist_div_left ha hKu hKv
    _ ≤ birkhoffCoeff (projDiam K) * hilbertDist v₁ v₂ :=
        birkhoff_hopf_contraction hK hv₁ hv₂
    _ = birkhoffCoeff (projDiam K) *
          hilbertDist (fun j ↦ ∑ k : ι, K k j * u k) (fun j ↦ ∑ k : ι, K k j * v k) := by
        rw [hilbertDist_div_left hb hKTu hKTv]
    _ ≤ birkhoffCoeff (projDiam K) * (birkhoffCoeff (projDiam K) * hilbertDist u v) :=
        mul_le_mul_of_nonneg_left
          (by simpa [projDiam_transpose] using
            birkhoff_hopf_contraction (K := fun j i ↦ K i j) (fun j i ↦ hK i j) hu hv)
          (birkhoffCoeff_nonneg (projDiam_nonneg hK))
    _ = birkhoffCoeff (projDiam K) ^ 2 * hilbertDist u v := by ring

/-- **Geometric convergence of Sinkhorn–Knopp iterates to any fixed point `u*`**. -/
@[main_result, folklore]
theorem sinkhorn_geometric_convergence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {K : ι → κ → ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ uStar : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (huStar : ∀ i, 0 < uStar i)
    (hfix : sinkhornStep K a b uStar = uStar) (n : ℕ) :
    hilbertDist ((sinkhornStep K a b)^[n] u₀) uStar ≤
      (birkhoffCoeff (projDiam K) ^ 2) ^ n * hilbertDist u₀ uStar := by
  have hpos_iter : ∀ k : ℕ, ∀ i, 0 < (sinkhornStep K a b)^[k] u₀ i := fun k ↦ by
    induction k with
    | zero => exact hu₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sinkhornStep_pos hK ha hb ih
  induction n with
  | zero => simp
  | succ n ih =>
    calc hilbertDist ((sinkhornStep K a b)^[n + 1] u₀) uStar
        = hilbertDist (sinkhornStep K a b ((sinkhornStep K a b)^[n] u₀))
            (sinkhornStep K a b uStar) := by
            rw [Function.iterate_succ_apply', hfix]
      _ ≤ birkhoffCoeff (projDiam K) ^ 2 *
            hilbertDist ((sinkhornStep K a b)^[n] u₀) uStar :=
          sinkhornStep_hilbert_contraction hK ha hb (hpos_iter n) huStar
      _ ≤ birkhoffCoeff (projDiam K) ^ 2 *
            ((birkhoffCoeff (projDiam K) ^ 2) ^ n * hilbertDist u₀ uStar) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (birkhoffCoeff (projDiam K) ^ 2) ^ (n + 1) * hilbertDist u₀ uStar := by
          rw [pow_succ]; ring

/-! ### Part 4: Exact `O(ε)` zero-regularization limit of entropic optimal transport -/

/-- Discrete Shannon entropy of a coupling `π : ι × κ → ℝ`: `H(π) = -∑_p π p log(π p)`. -/
noncomputable def couplingEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι × κ → ℝ) : ℝ :=
  -∑ p : ι × κ, π p * Real.log (π p)

theorem couplingEntropy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : ι × κ → ℝ} (hπ : π ∈ simplex (ι × κ)) : 0 ≤ couplingEntropy π := by
  rw [couplingEntropy, neg_nonneg]
  refine sum_nonpos fun p _ ↦ ?_
  by_cases hp : π p = 0
  · simp [hp]
  · have hpos : 0 < π p := lt_of_le_of_ne (hπ.1 p) (Ne.symm hp)
    have hle1 : π p ≤ 1 := (single_le_sum (fun q _ ↦ hπ.1 q) (mem_univ p)).trans_eq hπ.2
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)

/-- **Maximum entropy bound**: `H(π) ≤ log |ι| + log |κ|` for every coupling `π ∈ Δ(ι × κ)`! -/
theorem couplingEntropy_le_log_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {π : ι × κ → ℝ} (hπ : π ∈ simplex (ι × κ)) :
    couplingEntropy π ≤ Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ) := by
  set N : ℝ := (Fintype.card (ι × κ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : N = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by
    dsimp [N]; rw [Fintype.card_prod, Nat.cast_mul]
  rw [← Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne'
    (Nat.cast_pos.mpr Fintype.card_pos).ne', ← hcard]
  have hterm : ∀ p : ι × κ, π p - N⁻¹ ≤ π p * Real.log (N * π p) := fun p ↦ by
    by_cases hp : π p = 0
    · simp only [hp, zero_sub, mul_zero, Real.log_zero]; linarith [inv_pos.mpr hN_pos]
    · have hpos : 0 < π p := lt_of_le_of_ne (hπ.1 p) (Ne.symm hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hN_pos) hpos)
      rw [Real.log_div (inv_pos.mpr hN_pos).ne' hpos.ne', Real.log_inv] at hlog
      have h1 : 1 - N⁻¹ / π p ≤ Real.log (N * π p) := by
        rw [Real.log_mul hN_pos.ne' hpos.ne']; linarith
      have hm := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hm
      exact hm
  have hsum := sum_le_sum (s := univ) fun p _ ↦ hterm p
  have hlhs : ∑ p : ι × κ, (π p - N⁻¹) = 0 := by
    simp only [sum_sub_distrib, hπ.2, sum_const, card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (ι × κ) : ℝ) = N from rfl, mul_inv_cancel₀ hN_pos.ne', sub_self]
  have hrhs : ∑ p : ι × κ, π p * Real.log (N * π p) =
      Real.log N - couplingEntropy π := by
    rw [couplingEntropy, sub_neg_eq_add]
    calc ∑ p : ι × κ, π p * Real.log (N * π p)
        = ∑ p : ι × κ, (π p * Real.log N + π p * Real.log (π p)) :=
          sum_congr rfl fun p _ ↦ by
            by_cases hp : π p = 0
            · simp [hp]
            · rw [Real.log_mul hN_pos.ne' hp]; ring
      _ = Real.log N + ∑ p : ι × κ, π p * Real.log (π p) := by
          rw [sum_add_distrib, ← sum_mul, hπ.2, one_mul]
  linarith

/-- **Exact `O(ε)` zero-regularization entropic OT bound**:
for any cost `C`, optimal coupling `π₀`, and entropic optimal coupling `π_ε` (with `ε > 0`),
`0 ≤ OT_ε - OT_0 ≤ ε * (log |ι| + log |κ|)`! -/
@[main_result, folklore]
theorem entropic_ot_zero_reg_rate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (C : ι × κ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {π₀ π_ε : ι × κ → ℝ}
    (hπ₀ : π₀ ∈ simplex (ι × κ)) (hπ_ε : π_ε ∈ simplex (ι × κ))
    (hopt₀ : (∑ p, C p * π₀ p) ≤ (∑ p, C p * π_ε p))
    (hopt_ε : (∑ p, C p * π_ε p) - ε * couplingEntropy π_ε ≤
              (∑ p, C p * π₀ p) - ε * couplingEntropy π₀) :
    0 ≤ (∑ p, C p * π_ε p) - (∑ p, C p * π₀ p) ∧
    (∑ p, C p * π_ε p) - (∑ p, C p * π₀ p) ≤
      ε * (Real.log (Fintype.card ι : ℝ) + Real.log (Fintype.card κ : ℝ)) := by
  refine ⟨by linarith, ?_⟩
  have h1 := couplingEntropy_nonneg hπ₀
  have h2 := couplingEntropy_le_log_card hπ_ε
  nlinarith

end OptimizationDynamics.Transport.Sinkhorn
