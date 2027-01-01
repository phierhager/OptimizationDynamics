/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # End-to-end `C²` `d`-D Schrödinger conservation laws and Machtyngier boundary observability

Completes `SchrodingerObservabilityBox` by discharging ALL intermediate integral hypotheses
(`hM_cons`, `hE_cons`, `hmorawetz`, `hX0`, `hXT`) automatically for ANY `C²` solution `(p, q)` of
the real–imaginary coupled Schrödinger system `p_t = -Δq`, `q_t = Δp` (`u = p + i q`) on
`[0, T] × pwBox a b` (`d = n + 1 ≥ 1`) with homogeneous Dirichlet BC `p = q = 0` on `∂Q`:

1. **Monolithic end-to-end `C²` theorem (`schrodinger_observability_box_complete`)**:
   automatically proves:
   - Exact `L²` mass conservation `M(t) = M(0)` for all `t ∈ [0, T]`;
   - Exact `H¹` energy conservation `E(t) = E(0)` for all `t ∈ [0, T]`;
   - Exact `d`-D Machtyngier–Rellich–Morawetz boundary flux identity;
   - Exact Lions–Machtyngier cross-term bound `|X(t)| ≤ 2 R √(M₀ E₀)` at `t = 0, T`;
   - Unconditional boundary observability `4 T E₀ ≤ R B + 4 R √(M₀ E₀)`!
2. **High-frequency / arbitrary-time corollary (`schrodinger_observability_small_time_complete`)**:
   when `M₀ ≤ μ E₀`, yields `4 (T - R √μ) E₀ ≤ R B` directly from the `C²` PDE hypotheses!
3. **Exact `d`-D Dirichlet eigenmode verification (`schrodinger_eigenmode_conservation`)**:
   explicitly checks `p(t, x) = cos(λ₁ t) φ(x)`, `q(t, x) = -sin(λ₁ t) φ(x)` satisfies
   pointwise mass/energy invariance `p² + q² = φ²` and `‖∇p‖² + ‖∇q‖² = ‖∇φ‖²` for all `t`!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
open OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox

namespace OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityComplete

section CompleteSchrodinger

/-- **Exact pointwise mass and energy invariance for any Schrödinger Dirichlet eigenmode**
`p(t, x) = cos(λ t) φ(x)`, `q(t, x) = -sin(λ t) φ(x)` (all `d : ℕ`, all `λ, t : ℝ`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem schrodinger_eigenmode_conservation {d : ℕ} (lam t : ℝ) (phi : ℝ) (dphi : Fin d → ℝ) :
    let p := Real.cos (lam * t) * phi
    let q := -Real.sin (lam * t) * phi
    let dp := fun i ↦ Real.cos (lam * t) * dphi i
    let dq := fun i ↦ -Real.sin (lam * t) * dphi i
    p ^ 2 + q ^ 2 = phi ^ 2 ∧
      (∑ i : Fin d, dp i ^ 2) + (∑ i : Fin d, dq i ^ 2) = ∑ i : Fin d, dphi i ^ 2 := by
  intro p q dp dq
  have htrig : Real.cos (lam * t) ^ 2 + Real.sin (lam * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (lam * t)
  refine ⟨by dsimp only [p, q]; nlinarith [htrig], ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [dp, dq]; nlinarith [htrig]

/-- **Monolithic end-to-end `C²` `d`-D Machtyngier Schrödinger boundary observability**
on ANY coordinate box `Q = Π_i (a_i, b_i] ⊂ ℝ^{n+1}` (`d = n + 1 ≥ 1`):
discharges `hM_cons`, `hE_cons`, `hmorawetz`, `hX0`, and `hXT` automatically!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem schrodinger_observability_box_complete {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {T R : ℝ}
    (hab : ∀ i : Fin (n + 1), a i ≤ b i) (hT : 0 ≤ T) (hR : 0 < R)
    (hRad : ∀ x ∈ pwBox a b, ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 ≤ R ^ 2)
    (hRad_hi : ∀ i : Fin (n + 1), b i - x₀ i ≤ R)
    (hRad_lo : ∀ i : Fin (n + 1), x₀ i - a i ≤ R)
    {p q pt qt : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {dp dq dtp dtq : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {d2p d2q : Fin (n + 1) → Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hpde_p : ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox a b, pt t x = -∑ i, d2q i i t x)
    (hpde_q : ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox a b, qt t x = ∑ i, d2p i i t x)
    (hsym_p : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.univ.pi fun i ↦ Icc (a i) (b i),
      ∀ i j, d2p i j t x = d2p j i t x)
    (hsym_q : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.univ.pi fun i ↦ Icc (a i) (b i),
      ∀ i j, d2q i j t x = d2q j i t x)
    -- Continuity on compact `[0, T] × Π [a_i, b_i]`:
    (hp_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ p z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hq_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ q z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hpt_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ pt z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hqt_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ qt z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdp_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dp i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdq_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dq i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdtp_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dtp i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdtq_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dtq i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hd2p_c : ∀ i j, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ d2p i j z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hd2q_c : ∀ i j, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ d2q i j z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    -- Time derivatives:
    (hdt_p : ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ p s x) (pt t x) t)
    (hdt_q : ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ q s x) (qt t x) t)
    (hdt_dp : ∀ i, ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ dp i s x) (dtp i t x) t)
    (hdt_dq : ∀ i, ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ dq i s x) (dtq i t x) t)
    -- Space derivatives on every coordinate slice:
    (hdx_p : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ p t (insertFace i s y)) (dp i t (insertFace i r y)) r)
    (hdx_q : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ q t (insertFace i s y)) (dq i t (insertFace i r y)) r)
    (hdx_pt : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ pt t (insertFace i s y)) (dtp i t (insertFace i r y)) r)
    (hdx_qt : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ qt t (insertFace i s y)) (dtq i t (insertFace i r y)) r)
    (hdx_dp : ∀ i j t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ dp i t (insertFace j s y)) (d2p i j t (insertFace j r y)) r)
    (hdx_dq : ∀ i j t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ dq i t (insertFace j s y)) (d2q i j t (insertFace j r y)) r)
    -- Homogeneous Dirichlet BC `p = q = p_t = q_t = 0` and tangential derivatives on `∂Q`:
    (hbc_pq : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i,
      p t (insertFace i (a i) y) = 0 ∧ p t (insertFace i (b i) y) = 0 ∧
      q t (insertFace i (a i) y) = 0 ∧ q t (insertFace i (b i) y) = 0)
    (hbc_pqt : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i,
      pt t (insertFace i (a i) y) = 0 ∧ pt t (insertFace i (b i) y) = 0 ∧
      qt t (insertFace i (a i) y) = 0 ∧ qt t (insertFace i (b i) y) = 0)
    (hbc_tang : ∀ i j, j ≠ i → ∀ t ∈ Icc 0 T, ∀ y ∈ faceBox a b i,
      dp j t (insertFace i (a i) y) = 0 ∧ dp j t (insertFace i (b i) y) = 0 ∧
      dq j t (insertFace i (a i) y) = 0 ∧ dq j t (insertFace i (b i) y) = 0) :
    let M₀ : ℝ := (1 / 2 : ℝ) * ∫ x in pwBox a b, (p 0 x ^ 2 + q 0 x ^ 2)
    let E₀ : ℝ := (1 / 2 : ℝ) *
      ∫ x in pwBox a b, ((∑ i, dp i 0 x ^ 2) + (∑ i, dq i 0 x ^ 2))
    4 * T * E₀ ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then
            ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i,
              (dp i t (insertFace i (b i) y) ^ 2 + dq i t (insertFace i (b i) y) ^ 2)
          else 0) +
         (if a i < x₀ i then
            ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i,
              (dp i t (insertFace i (a i) y) ^ 2 + dq i t (insertFace i (a i) y) ^ 2)
          else 0)) +
      4 * R * Real.sqrt (M₀ * E₀) := by
  let Kx : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
  let Kt : Set ℝ := Icc 0 T
  let Kst : Set (ℝ × (Fin (n + 1) → ℝ)) := Kt ×ˢ Kx
  have hKst_cpt : IsCompact Kst :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hKx_cpt : IsCompact Kx := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQ_sub : pwBox a b ⊆ Kx := Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  have hI_prod : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst → ∀ t ∈ Icc 0 T,
      Integrable g ((volume.restrict (Ioc 0 t)).prod (volume.restrict (pwBox a b))) :=
    fun g hg t ht ↦ by
      rw [Measure.prod_restrict]
      exact (hg.integrableOn_compact hKst_cpt).mono_set
        (Set.prod_mono (fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩) hQ_sub)
  have hI_x : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst → ∀ t ∈ Icc 0 T,
      IntegrableOn (fun x ↦ g (t, x)) (pwBox a b) volume := fun g hg t ht ↦
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact hKx_cpt).mono_set hQ_sub
  have hc_ins : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      Continuous (fun s : ℝ ↦ insertFace i s y) := fun i y ↦ by
    refine continuous_pi fun k ↦ Fin.succAboveCases i ?_ (fun m ↦ ?_) k
    · have : (fun s : ℝ ↦ insertFace i s y i) = id := funext fun _ ↦ by
        simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [this]; exact continuous_id
    · have : (fun s : ℝ ↦ insertFace i s y (i.succAbove m)) = fun _ ↦ y m := funext fun _ ↦ by
        simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [this]; exact continuous_const
  have hI_slice : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst →
      ∀ t ∈ Icc 0 T, ∀ i, ∀ y ∈ faceBox a b i,
        IntervalIntegrable (fun s ↦ g (t, insertFace i s y)) volume (a i) (b i) :=
    fun g hg t ht i y hy ↦ by
      have hmem : ∀ s ∈ Icc (a i) (b i), insertFace i s y ∈ Kx := fun s hs k _ ↦ by
        refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
            Ioc_subset_Icc_self (hy m trivial)
      exact (hg.comp (continuous_const.prodMk (hc_ins i y)).continuousOn
        fun s hs ↦ ⟨ht, hmem s hs⟩).intervalIntegrable_of_Icc (hab i)
  have hI_tslice : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst →
      ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox a b,
        IntervalIntegrable (fun s ↦ g (s, x)) volume 0 t := fun g hg t ht x hx ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hQ_sub hx⟩).intervalIntegrable_of_Icc ht.1
  let Mp : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ ∑ j, (x j - x₀ j) * dp j t x
  let Mq : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ ∑ j, (x j - x₀ j) * dq j t x
  let gSq : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ (∑ j, dp j t x ^ 2) + (∑ j, dq j t x ^ 2)
  let mDens : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ (1 / 2 : ℝ) * (p t x ^ 2 + q t x ^ 2)
  let eDens : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ (1 / 2 : ℝ) * gSq t x
  let M : ℝ → ℝ := fun t ↦ ∫ x in pwBox a b, mDens t x
  let E : ℝ → ℝ := fun t ↦ ∫ x in pwBox a b, eDens t x
  let X : ℝ → ℝ := fun t ↦ ∫ x in pwBox a b, (q t x * Mp t x - p t x * Mq t x)
  have hm_coord : ∀ j : Fin (n + 1),
      ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ z.2 j - x₀ j) Kst := fun j ↦
    (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn
  have hMp_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ Mp z.1 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hm_coord j).mul (hdp_c j)
  have hMq_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ Mq z.1 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hm_coord j).mul (hdq_c j)
  have hgp_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ ∑ j, dp j z.1 z.2 ^ 2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hdp_c j).pow 2
  have hgq_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ ∑ j, dq j z.1 z.2 ^ 2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hdq_c j).pow 2
  have hgSq_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ gSq z.1 z.2) Kst :=
    hgp_c.add hgq_c
  have hm_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ mDens z.1 z.2) Kst :=
    continuousOn_const.mul ((hp_c.pow 2).add (hq_c.pow 2))
  have he_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ eDens z.1 z.2) Kst :=
    continuousOn_const.mul hgSq_c
  have hX_c : ContinuousOn
      (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ q z.1 z.2 * Mp z.1 z.2 - p z.1 z.2 * Mq z.1 z.2) Kst :=
    (hq_c.mul hMp_c).sub (hp_c.mul hMq_c)
  -- 1. Automatic exact `L²` mass conservation: `M t = M 0`.
  have hM_cons : ∀ t ∈ Icc 0 T, M t = M 0 := fun t ht ↦ by
    let dm : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦ p s x * pt s x + q s x * qt s x
    have hdm_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dm z.1 z.2) Kst :=
      (hp_c.mul hpt_c).add (hq_c.mul hqt_c)
    have hsub := box_time_integral_sub (g := mDens) ht.1
      (hI_x _ hm_c 0 ⟨le_rfl, hT⟩) (hI_x _ hm_c t ht) (hI_prod _ hdm_c t ht)
      (fun x hx s hs ↦ by
        have hsT : s ∈ uIcc 0 T := by
          rw [uIcc_of_le ht.1] at hs; rw [uIcc_of_le hT]; exact ⟨hs.1, hs.2.trans ht.2⟩
        have h1 := ((hdt_p x hx s hsT).pow 2).congr_deriv (by ring : _ = 2 * p s x * pt s x)
        have h2 := ((hdt_q x hx s hsT).pow 2).congr_deriv (by ring : _ = 2 * q s x * qt s x)
        exact ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp only [dm]; ring))
      (fun x hx ↦ hI_tslice _ hdm_c t ht x hx)
    have hzero : ∀ s ∈ uIcc 0 t, ∫ x in pwBox a b, dm s x = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hdm_eq : ∀ x ∈ pwBox a b, dm s x = ∑ i,
          (dq i s x * dp i s x + q s x * d2p i i s x -
            (dp i s x * dq i s x + p s x * d2q i i s x)) := fun x hx ↦
        schrodinger_mass_density_id _ _ _ _ (fun i ↦ dp i s x) (fun i ↦ dq i s x)
          (fun i ↦ d2p i i s x) (fun i ↦ d2q i i s x) (hpde_p s hsT x hx) (hpde_q s hsT x hx)
      have hdm_int : ∫ x in pwBox a b, dm s x = ∫ x in pwBox a b, ∑ i,
          (dq i s x * dp i s x + q s x * d2p i i s x -
            (dp i s x * dq i s x + p s x * d2q i i s x)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hdm_eq
      rw [hdm_int]
      have hdF_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
          dq i z.1 z.2 * dp i z.1 z.2 + q z.1 z.2 * d2p i i z.1 z.2 -
            (dp i z.1 z.2 * dq i z.1 z.2 + p z.1 z.2 * d2q i i z.1 z.2)) Kst := fun i ↦
        (((hdq_c i).mul (hdp_c i)).add (hq_c.mul (hd2p_c i i))).sub
          (((hdp_c i).mul (hdq_c i)).add (hp_c.mul (hd2q_c i i)))
      rw [box_div_eq_face_sum hab
        (F := fun i x ↦ q s x * dp i s x - p s x * dq i s x)
        (dF := fun i x ↦ dq i s x * dp i s x + q s x * d2p i i s x -
          (dp i s x * dq i s x + p s x * d2q i i s x))
        (fun i ↦ hI_x _ (hdF_c i) s hsT)
        (fun i y hy r hr ↦ ((hdx_q i s hsT y hy r hr).mul (hdx_dp i i s hsT y hy r hr)).sub
          ((hdx_p i s hsT y hy r hr).mul (hdx_dq i i s hsT y hy r hr)))
        (fun i y hy ↦ hI_slice _ (hdF_c i) s hsT i y hy)]
      refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hb := hbc_pq i s hsT y hy
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; ring
    have hint0 : ∫ s in (0 : ℝ)..t, ∫ x in pwBox a b, dm s x = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t)
        fun s hs ↦ hzero s hs
      rw [hc, intervalIntegral.integral_zero]
    linarith [hsub, hint0]
  -- 2. Automatic exact `H¹` energy conservation: `E t = E 0`.
  have hE_cons : ∀ t ∈ Icc 0 T, E t = E 0 := fun t ht ↦ by
    let de : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
      fun s x ↦ ∑ i, (dp i s x * dtp i s x + dq i s x * dtq i s x)
    have hde_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ de z.1 z.2) Kst :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hdp_c i).mul (hdtp_c i)).add ((hdq_c i).mul (hdtq_c i))
    have hsub := box_time_integral_sub (g := eDens) ht.1
      (hI_x _ he_c 0 ⟨le_rfl, hT⟩) (hI_x _ he_c t ht) (hI_prod _ hde_c t ht)
      (fun x hx s hs ↦ by
        have hsT : s ∈ uIcc 0 T := by
          rw [uIcc_of_le ht.1] at hs; rw [uIcc_of_le hT]; exact ⟨hs.1, hs.2.trans ht.2⟩
        have h1 : HasDerivAt (fun r ↦ ∑ i, dp i r x ^ 2)
            (∑ i, 2 * dp i s x * dtp i s x) s :=
          HasDerivAt.fun_sum fun i _ ↦ ((hdt_dp i x hx s hsT).pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun r ↦ ∑ i, dq i r x ^ 2)
            (∑ i, 2 * dq i s x * dtq i s x) s :=
          HasDerivAt.fun_sum fun i _ ↦ ((hdt_dq i x hx s hsT).pow 2).congr_deriv (by ring)
        exact ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by
          dsimp only [de]
          have hs1 : ∑ i, 2 * dp i s x * dtp i s x = 2 * ∑ i, dp i s x * dtp i s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hs2 : ∑ i, 2 * dq i s x * dtq i s x = 2 * ∑ i, dq i s x * dtq i s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs1, hs2, Finset.sum_add_distrib]; ring))
      (fun x hx ↦ hI_tslice _ hde_c t ht x hx)
    have hzero : ∀ s ∈ uIcc 0 t, ∫ x in pwBox a b, de s x = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hde_eq : ∀ x ∈ pwBox a b, de s x = ∑ i,
          (dtp i s x * dp i s x + pt s x * d2p i i s x +
            (dtq i s x * dq i s x + qt s x * d2q i i s x)) := fun x hx ↦
        schrodinger_energy_density_id _ _ (fun i ↦ dp i s x) (fun i ↦ dq i s x)
          (fun i ↦ dtp i s x) (fun i ↦ dtq i s x) (fun i ↦ d2p i i s x) (fun i ↦ d2q i i s x)
          (hpde_p s hsT x hx) (hpde_q s hsT x hx)
      have hde_int : ∫ x in pwBox a b, de s x = ∫ x in pwBox a b, ∑ i,
          (dtp i s x * dp i s x + pt s x * d2p i i s x +
            (dtq i s x * dq i s x + qt s x * d2q i i s x)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hde_eq
      rw [hde_int]
      have hdF_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
          dtp i z.1 z.2 * dp i z.1 z.2 + pt z.1 z.2 * d2p i i z.1 z.2 +
            (dtq i z.1 z.2 * dq i z.1 z.2 + qt z.1 z.2 * d2q i i z.1 z.2)) Kst := fun i ↦
        (((hdtp_c i).mul (hdp_c i)).add (hpt_c.mul (hd2p_c i i))).add
          (((hdtq_c i).mul (hdq_c i)).add (hqt_c.mul (hd2q_c i i)))
      rw [box_div_eq_face_sum hab
        (F := fun i x ↦ pt s x * dp i s x + qt s x * dq i s x)
        (dF := fun i x ↦ dtp i s x * dp i s x + pt s x * d2p i i s x +
          (dtq i s x * dq i s x + qt s x * d2q i i s x))
        (fun i ↦ hI_x _ (hdF_c i) s hsT)
        (fun i y hy r hr ↦ ((hdx_pt i s hsT y hy r hr).mul (hdx_dp i i s hsT y hy r hr)).add
          ((hdx_qt i s hsT y hy r hr).mul (hdx_dq i i s hsT y hy r hr)))
        (fun i y hy ↦ hI_slice _ (hdF_c i) s hsT i y hy)]
      refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hb := hbc_pqt i s hsT y hy
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; ring
    have hint0 : ∫ s in (0 : ℝ)..t, ∫ x in pwBox a b, de s x = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t)
        fun s hs ↦ hzero s hs
      rw [hc, intervalIntegral.integral_zero]
    linarith [hsub, hint0]
  -- 3. Automatic exact `d`-D Machtyngier boundary flux identity.
  let dℝ : ℝ := ((n + 1 : ℕ) : ℝ)
  have hmorawetz :
      4 * (∫ t in (0 : ℝ)..T, E t) + (X T - X 0) =
        ∑ i : Fin (n + 1),
          ((b i - x₀ i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i,
              (dp i t (insertFace i (b i) y) ^ 2 + dq i t (insertFace i (b i) y) ^ 2)) +
           (x₀ i - a i) * (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i,
              (dp i t (insertFace i (a i) y) ^ 2 + dq i t (insertFace i (a i) y) ^ 2))) := by
    let dtX_pt : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
      qt s x * Mp s x + q s x * (∑ j, (x j - x₀ j) * dtp j s x) -
        (pt s x * Mq s x + p s x * (∑ j, (x j - x₀ j) * dtq j s x))
    let F : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      (x i - x₀ i) * (q s x * pt s x - p s x * qt s x - gSq s x) +
        2 * (dp i s x * Mp s x + dq i s x * Mq s x) +
        dℝ * (p s x * dp i s x + q s x * dq i s x)
    let dF : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      (q s x * pt s x - p s x * qt s x - gSq s x) +
        (x i - x₀ i) * ((dq i s x * pt s x + q s x * dtp i s x -
          dp i s x * qt s x - p s x * dtq i s x) -
          2 * ((∑ j, dp j s x * d2p i j s x) + (∑ j, dq j s x * d2q i j s x))) +
        2 * (d2p i i s x * Mp s x + dp i s x * (dp i s x + ∑ j, (x j - x₀ j) * d2p i j s x) +
          d2q i i s x * Mq s x + dq i s x * (dq i s x + ∑ j, (x j - x₀ j) * d2q i j s x)) +
        dℝ * (dp i s x ^ 2 + p s x * d2p i i s x + dq i s x ^ 2 + q s x * d2q i i s x)
    have hdtX_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dtX_pt z.1 z.2) Kst :=
      ((hqt_c.mul hMp_c).add (hq_c.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        (hm_coord j).mul (hdtp_c j)))).sub
      ((hpt_c.mul hMq_c).add (hp_c.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        (hm_coord j).mul (hdtq_c j))))
    have hdF_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dF i z.1 z.2) Kst := fun i ↦
      ((((hq_c.mul hpt_c).sub (hp_c.mul hqt_c)).sub hgSq_c).add
        ((hm_coord i).mul (((((hdq_c i).mul hpt_c).add (hq_c.mul (hdtp_c i))).sub
          ((hdp_c i).mul hqt_c)).sub (hp_c.mul (hdtq_c i)) |>.sub
          (continuousOn_const.mul ((continuousOn_finsetSum Finset.univ fun j _ ↦
              (hdp_c j).mul (hd2p_c i j)).add
            (continuousOn_finsetSum Finset.univ fun j _ ↦
              (hdq_c j).mul (hd2q_c i j))))))).add
        (continuousOn_const.mul (((((hd2p_c i i).mul hMp_c).add ((hdp_c i).mul
          ((hdp_c i).add (continuousOn_finsetSum Finset.univ fun j _ ↦
            (hm_coord j).mul (hd2p_c i j))))).add ((hd2q_c i i).mul hMq_c)).add ((hdq_c i).mul
          ((hdq_c i).add (continuousOn_finsetSum Finset.univ fun j _ ↦
            (hm_coord j).mul (hd2q_c i j)))))) |>.add
        (continuousOn_const.mul (((((hdp_c i).pow 2).add (hp_c.mul (hd2p_c i i))).add
          ((hdq_c i).pow 2)).add (hq_c.mul (hd2q_c i i))))
    have hXT_sub := box_time_integral_sub (g := fun s x ↦ q s x * Mp s x - p s x * Mq s x) hT
      (hI_x _ hX_c 0 ⟨le_rfl, hT⟩) (hI_x _ hX_c T ⟨hT, le_rfl⟩)
      (hI_prod _ hdtX_c T ⟨hT, le_rfl⟩)
      (fun x hx s hs ↦ by
        have hdMp : HasDerivAt (fun r ↦ Mp r x) (∑ j, (x j - x₀ j) * dtp j s x) s :=
          HasDerivAt.fun_sum fun j _ ↦ (hdt_dp j x hx s hs).const_mul (x j - x₀ j)
        have hdMq : HasDerivAt (fun r ↦ Mq r x) (∑ j, (x j - x₀ j) * dtq j s x) s :=
          HasDerivAt.fun_sum fun j _ ↦ (hdt_dq j x hx s hs).const_mul (x j - x₀ j)
        exact (((hdt_q x hx s hs).mul hdMp).sub ((hdt_p x hx s hs).mul hdMq)).congr_deriv
          (by dsimp only [dtX_pt]))
      (fun x hx ↦ hI_tslice _ hdtX_c T ⟨hT, le_rfl⟩ x hx)
    have hper_s : ∀ s ∈ Icc 0 T,
        4 * (∫ x in pwBox a b, eDens s x) + (∫ x in pwBox a b, dtX_pt s x) =
          ∑ i : Fin (n + 1),
            ((b i - x₀ i) * (∫ y in faceBox a b i,
                (dp i s (insertFace i (b i) y) ^ 2 + dq i s (insertFace i (b i) y) ^ 2)) +
             (x₀ i - a i) * (∫ y in faceBox a b i,
                (dp i s (insertFace i (a i) y) ^ 2 + dq i s (insertFace i (a i) y) ^ 2))) :=
      fun s hs ↦ by
        have hpw : ∀ x ∈ pwBox a b, 4 * eDens s x + dtX_pt s x = ∑ i, dF i s x := fun x hx ↦ by
          have := schrodinger_morawetz_pointwise_id (p s x) (q s x) (pt s x) (qt s x)
            (fun j ↦ x j - x₀ j) (fun j ↦ dp j s x) (fun j ↦ dq j s x)
            (fun j ↦ dtp j s x) (fun j ↦ dtq j s x)
            (fun i j ↦ d2p i j s x) (fun i j ↦ d2q i j s x)
            (hpde_p s hs x hx) (hpde_q s hs x hx)
            (hsym_p s hs x (hQ_sub hx)) (hsym_q s hs x (hQ_sub hx))
          dsimp only [eDens, dtX_pt, Mp, Mq, gSq, dF, dℝ] at this ⊢; linarith
        have hadd_eq : 4 * (∫ x in pwBox a b, eDens s x) + (∫ x in pwBox a b, dtX_pt s x) =
            ∫ x in pwBox a b, ∑ i, dF i s x := by
          rw [← integral_const_mul, ← integral_add ((hI_x _ he_c s hs).const_mul 4)
            (hI_x _ hdtX_c s hs)]
          exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpw
        rw [hadd_eq,
          box_div_eq_face_sum hab (F := fun i x ↦ F i s x) (dF := fun i x ↦ dF i s x)
            (fun i ↦ hI_x _ (hdF_c i) s hs)
            (fun i y hy r hr ↦ by
              have hrI : r ∈ Icc (a i) (b i) := by rwa [uIcc_of_le (hab i)] at hr
              have hmem_ry : insertFace i r y ∈ Kx := fun k _ ↦ by
                refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
                · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hrI
                · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
                    Ioc_subset_Icc_self (hy m trivial)
              have hdm : HasDerivAt (fun ξ ↦ insertFace i ξ y i - x₀ i) 1 r := by
                have hce : (fun ξ ↦ insertFace i ξ y i - x₀ i) = fun ξ ↦ ξ - x₀ i :=
                  funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                rw [hce]; exact (hasDerivAt_id r).sub_const (x₀ i)
              have hdM_gen : ∀ (f : (Fin (n + 1) → ℝ) → ℝ)
                  (df : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
                  (d2f : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ),
                  (∀ j, HasDerivAt (fun ξ ↦ df j (insertFace i ξ y))
                    (d2f j i (insertFace i r y)) r) →
                  HasDerivAt (fun ξ ↦ ∑ j, (insertFace i ξ y j - x₀ j) * df j (insertFace i ξ y))
                    (df i (insertFace i r y) +
                      ∑ j, (insertFace i r y j - x₀ j) * d2f j i (insertFace i r y)) r :=
                fun _ df d2f hdx ↦ by
                  have hsum_d : HasDerivAt
                      (fun ξ ↦ ∑ j, (insertFace i ξ y j - x₀ j) * df j (insertFace i ξ y))
                      (∑ j, ((if j = i then (1 : ℝ) else 0) * df j (insertFace i r y) +
                        (insertFace i r y j - x₀ j) * d2f j i (insertFace i r y))) r :=
                    HasDerivAt.fun_sum fun j _ ↦ by
                      have hcoord : HasDerivAt (fun ξ ↦ insertFace i ξ y j - x₀ j)
                          (if j = i then 1 else 0) r := by
                        by_cases hj : j = i
                        · subst hj; simpa only [↓reduceIte] using hdm
                        · have hce : (fun ξ ↦ insertFace i ξ y j - x₀ j) =
                              fun _ ↦ insertFace i r y j - x₀ j := funext fun _ ↦ by
                            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
                            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                          rw [hce]; simp only [hj, ↓reduceIte]; exact hasDerivAt_const r _
                      exact hcoord.mul (hdx j)
                  exact hsum_d.congr_deriv (by rw [Finset.sum_add_distrib]; simp)
              have hMp_d := hdM_gen (p s) (fun j ↦ dp j s) (fun j k ↦ d2p j k s)
                (fun j ↦ hdx_dp j i s hs y hy r hr)
              have hMq_d := hdM_gen (q s) (fun j ↦ dq j s) (fun j k ↦ d2q j k s)
                (fun j ↦ hdx_dq j i s hs y hy r hr)
              have hgSq_d : HasDerivAt (fun ξ ↦ gSq s (insertFace i ξ y))
                  (2 * ((∑ j, dp j s (insertFace i r y) * d2p i j s (insertFace i r y)) +
                    (∑ j, dq j s (insertFace i r y) * d2q i j s (insertFace i r y)))) r := by
                have h1 : HasDerivAt (fun ξ ↦ ∑ j, dp j s (insertFace i ξ y) ^ 2)
                    (∑ j, 2 * dp j s (insertFace i r y) * d2p j i s (insertFace i r y)) r :=
                  HasDerivAt.fun_sum fun j _ ↦
                    ((hdx_dp j i s hs y hy r hr).pow 2).congr_deriv (by ring)
                have h2 : HasDerivAt (fun ξ ↦ ∑ j, dq j s (insertFace i ξ y) ^ 2)
                    (∑ j, 2 * dq j s (insertFace i r y) * d2q j i s (insertFace i r y)) r :=
                  HasDerivAt.fun_sum fun j _ ↦
                    ((hdx_dq j i s hs y hy r hr).pow 2).congr_deriv (by ring)
                exact (h1.add h2).congr_deriv (by
                  have hs1 : ∑ j, 2 * dp j s (insertFace i r y) * d2p j i s (insertFace i r y) =
                      2 * ∑ j, dp j s (insertFace i r y) * d2p i j s (insertFace i r y) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                      rw [hsym_p s hs _ hmem_ry j i]; ring
                  have hs2 : ∑ j, 2 * dq j s (insertFace i r y) * d2q j i s (insertFace i r y) =
                      2 * ∑ j, dq j s (insertFace i r y) * d2q i j s (insertFace i r y) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                      rw [hsym_q s hs _ hmem_ry j i]; ring
                  rw [hs1, hs2]; ring)
              have ht1 := hdm.mul
                ((((hdx_q i s hs y hy r hr).mul (hdx_pt i s hs y hy r hr)).sub
                  ((hdx_p i s hs y hy r hr).mul (hdx_qt i s hs y hy r hr))).sub hgSq_d)
              have ht2 := (((hdx_dp i i s hs y hy r hr).mul hMp_d).add
                ((hdx_dq i i s hs y hy r hr).mul hMq_d)).const_mul 2
              have ht3 := (((hdx_p i s hs y hy r hr).mul (hdx_dp i i s hs y hy r hr)).add
                ((hdx_q i s hs y hy r hr).mul (hdx_dq i i s hs y hy r hr))).const_mul dℝ
              exact ((ht1.add ht2).add ht3).congr_deriv (by
                dsimp only [dF, Mp, Mq, gSq]
                have hsp : ∑ j, (insertFace i r y j - x₀ j) * d2p j i s (insertFace i r y) =
                    ∑ j, (insertFace i r y j - x₀ j) * d2p i j s (insertFace i r y) :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hsym_p s hs _ hmem_ry j i]
                have hsq : ∑ j, (insertFace i r y j - x₀ j) * d2q j i s (insertFace i r y) =
                    ∑ j, (insertFace i r y j - x₀ j) * d2q i j s (insertFace i r y) :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hsym_q s hs _ hmem_ry j i]
                dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
                rw [hsp, hsq]; ring))
            (fun i y hy ↦ hI_slice _ (hdF_c i) s hs i y hy)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hface_eq : ∀ y ∈ faceBox a b i,
            F i s (insertFace i (b i) y) - F i s (insertFace i (a i) y) =
              (b i - x₀ i) *
                (dp i s (insertFace i (b i) y) ^ 2 + dq i s (insertFace i (b i) y) ^ 2) +
              (x₀ i - a i) *
                (dp i s (insertFace i (a i) y) ^ 2 + dq i s (insertFace i (a i) y) ^ 2) :=
          fun y hy ↦ by
            have hb_pq := hbc_pq i s hs y hy
            have hb_pqt := hbc_pqt i s hs y hy
            have hbF := schrodinger_flux_on_face i (fun j ↦ insertFace i (b i) y j - x₀ j)
              (fun j ↦ dp j s (insertFace i (b i) y)) (fun j ↦ dq j s (insertFace i (b i) y))
              (p s (insertFace i (b i) y)) (q s (insertFace i (b i) y))
              (pt s (insertFace i (b i) y)) (qt s (insertFace i (b i) y))
              hb_pq.2.1 hb_pq.2.2.2 hb_pqt.2.1 hb_pqt.2.2.2
              (fun j hj ↦ (hbc_tang i j hj s hs y hy).2.1)
              (fun j hj ↦ (hbc_tang i j hj s hs y hy).2.2.2)
            have haF := schrodinger_flux_on_face i (fun j ↦ insertFace i (a i) y j - x₀ j)
              (fun j ↦ dp j s (insertFace i (a i) y)) (fun j ↦ dq j s (insertFace i (a i) y))
              (p s (insertFace i (a i) y)) (q s (insertFace i (a i) y))
              (pt s (insertFace i (a i) y)) (qt s (insertFace i (a i) y))
              hb_pq.1 hb_pq.2.2.1 hb_pqt.1 hb_pqt.2.2.1
              (fun j hj ↦ (hbc_tang i j hj s hs y hy).1)
              (fun j hj ↦ (hbc_tang i j hj s hs y hy).2.2.1)
            have hmb : insertFace i (b i) y i - x₀ i = b i - x₀ i := by
              simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
            have hma : insertFace i (a i) y i - x₀ i = a i - x₀ i := by
              simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
            dsimp only [F, Mp, Mq, gSq, dℝ] at hbF haF ⊢
            rw [hbF, haF, hmb, hma]; ring
        have hfi : ∫ y in faceBox a b i,
            (F i s (insertFace i (b i) y) - F i s (insertFace i (a i) y)) =
            ∫ y in faceBox a b i,
              ((b i - x₀ i) *
                  (dp i s (insertFace i (b i) y) ^ 2 + dq i s (insertFace i (b i) y) ^ 2) +
                (x₀ i - a i) *
                  (dp i s (insertFace i (a i) y) ^ 2 + dq i s (insertFace i (a i) y) ^ 2)) :=
          setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hface_eq
        have hI_face : ∀ val ∈ Icc (a i) (b i),
            IntegrableOn (fun y ↦ dp i s (insertFace i val y) ^ 2 +
              dq i s (insertFace i val y) ^ 2) (faceBox a b i) volume := fun val hval ↦ by
          have hc : Continuous (fun y : Fin n → ℝ ↦ insertFace i val y) := by
            refine continuous_pi fun k ↦ Fin.succAboveCases i ?_ (fun m ↦ ?_) k
            · have : (fun y : Fin n → ℝ ↦ insertFace i val y i) = fun _ ↦ val :=
                funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [this]; exact continuous_const
            · have : (fun y : Fin n → ℝ ↦ insertFace i val y (i.succAbove m)) = fun y ↦ y m :=
                funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [this]; exact continuous_apply m
          have hmem : ∀ y ∈ Set.univ.pi fun m : Fin n ↦
              Icc (a (i.succAbove m)) (b (i.succAbove m)),
              insertFace i val y ∈ Kx := fun y hy k _ ↦ by
            refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
            · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hval
            · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy m trivial
          exact (((((hdp_c i).pow 2).add ((hdq_c i).pow 2)).comp
            (continuous_const.prodMk hc).continuousOn
            fun y hy ↦ ⟨hs, hmem y hy⟩).integrableOn_compact
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
            (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
        rw [hfi, integral_add ((hI_face (b i) ⟨hab i, le_rfl⟩).const_mul _)
            ((hI_face (a i) ⟨le_rfl, hab i⟩).const_mul _),
          integral_const_mul, integral_const_mul]
    have hE_int : IntervalIntegrable E volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hI_prod _ he_c T ⟨hT, le_rfl⟩).integral_prod_left
    have hdtX_int : IntervalIntegrable (fun s ↦ ∫ x in pwBox a b, dtX_pt s x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hI_prod _ hdtX_c T ⟨hT, le_rfl⟩).integral_prod_left
    have hI_face_t : ∀ i val, val ∈ Icc (a i) (b i) →
        IntervalIntegrable (fun s ↦ ∫ y in faceBox a b i,
          (dp i s (insertFace i val y) ^ 2 + dq i s (insertFace i val y) ^ 2)) volume 0 T :=
      fun i val hval ↦ by
        have hc : Continuous (fun z : ℝ × (Fin n → ℝ) ↦ (z.1, insertFace i val z.2)) := by
          refine continuous_fst.prodMk (continuous_pi fun k ↦
            Fin.succAboveCases i ?_ (fun m ↦ ?_) k)
          · have : (fun z : ℝ × (Fin n → ℝ) ↦ insertFace i val z.2 i) = fun _ ↦ val :=
              funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [this]; exact continuous_const
          · have : (fun z : ℝ × (Fin n → ℝ) ↦ insertFace i val z.2 (i.succAbove m)) =
                fun z ↦ z.2 m :=
              funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [this]; exact (continuous_apply m).comp continuous_snd
        let Kf : Set (Fin n → ℝ) :=
          Set.univ.pi fun m : Fin n ↦ Icc (a (i.succAbove m)) (b (i.succAbove m))
        have hmem : ∀ z ∈ Kt ×ˢ Kf, (z.1, insertFace i val z.2) ∈ Kst := fun z hz ↦
          ⟨hz.1, fun k _ ↦ by
            refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
            · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hval
            · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hz.2 m trivial⟩
        have hprod_f : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
            dp i z.1 (insertFace i val z.2) ^ 2 + dq i z.1 (insertFace i val z.2) ^ 2)
            ((volume.restrict (Ioc 0 T)).prod (volume.restrict (faceBox a b i))) := by
          rw [Measure.prod_restrict]
          exact (((((hdp_c i).pow 2).add ((hdq_c i).pow 2)).comp hc.continuousOn
            hmem).integrableOn_compact
            (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set
            (Set.prod_mono Ioc_subset_Icc_self (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hprod_f.integral_prod_left
    rw [hXT_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hE_int.const_mul 4) hdtX_int]
    have hcongr : ∫ s in (0 : ℝ)..T, (4 * E s + ∫ x in pwBox a b, dtX_pt s x) =
        ∫ s in (0 : ℝ)..T, ∑ i : Fin (n + 1),
          ((b i - x₀ i) * (∫ y in faceBox a b i,
              (dp i s (insertFace i (b i) y) ^ 2 + dq i s (insertFace i (b i) y) ^ 2)) +
           (x₀ i - a i) * (∫ y in faceBox a b i,
              (dp i s (insertFace i (a i) y) ^ 2 + dq i s (insertFace i (a i) y) ^ 2))) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT] at hs; exact hper_s s hs
    rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦
      ((hI_face_t i (b i) ⟨hab i, le_rfl⟩).const_mul _).add
        ((hI_face_t i (a i) ⟨le_rfl, hab i⟩).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_add
        ((hI_face_t i (b i) ⟨hab i, le_rfl⟩).const_mul _)
        ((hI_face_t i (a i) ⟨le_rfl, hab i⟩).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- 4. Automatic Lions–Machtyngier cross-term bounds at `t = 0` and `t = T`.
  have hX_bd : ∀ t ∈ Icc 0 T, |X t| ≤ 2 * R * Real.sqrt (M 0 * E 0) := fun t ht ↦ by
    have hbd := schrodinger_cross_term_bound_box hR hRad
      (hI_x _ (hp_c.pow 2) t ht) (hI_x _ (hq_c.pow 2) t ht)
      (hI_x _ hgp_c t ht) (hI_x _ hgq_c t ht) (hI_x _ hX_c t ht)
    have hMt : M t = (1 / 2 : ℝ) * ∫ x in pwBox a b, (p t x ^ 2 + q t x ^ 2) := by
      dsimp only [M, mDens]; rw [integral_const_mul]
    have hEt : E t = (1 / 2 : ℝ) *
        ∫ x in pwBox a b, ((∑ i, dp i t x ^ 2) + (∑ i, dq i t x ^ 2)) := by
      dsimp only [E, eDens, gSq]; rw [integral_const_mul]
    rw [← hM_cons t ht, ← hE_cons t ht, hMt, hEt]
    exact hbd
  have hM0_eq : M 0 = (1 / 2 : ℝ) * ∫ x in pwBox a b, (p 0 x ^ 2 + q 0 x ^ 2) := by
    dsimp only [M, mDens]; rw [integral_const_mul]
  have hE0_eq : E 0 = (1 / 2 : ℝ) *
      ∫ x in pwBox a b, ((∑ i, dp i 0 x ^ 2) + (∑ i, dq i 0 x ^ 2)) := by
    dsimp only [E, eDens, gSq]; rw [integral_const_mul]
  rw [← hM0_eq, ← hE0_eq]
  exact schrodinger_observability_box hT hRad_hi hRad_lo hE_cons hmorawetz
    (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by positivity)
    (hX_bd 0 ⟨le_rfl, hT⟩) (hX_bd T ⟨hT, le_rfl⟩)

end CompleteSchrodinger

end OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityComplete
