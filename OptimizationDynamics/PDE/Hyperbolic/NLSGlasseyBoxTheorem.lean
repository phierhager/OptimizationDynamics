/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete
public import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
public import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # End-to-end `C²` focusing NLS Glassey–Kavian blow-up theorem on star-shaped boxes

Completes the monolithic `C²` PDE triad (`WaveObservabilityComplete`,
`SchrodingerObservabilityComplete`, and `NLSGlasseyBoxTheorem`) with **ZERO assumed `hE_cons`,
ZERO assumed `hdV`, and ZERO assumed `hvirial`**:

1. **General `C²` Glassey–Kavian blow-up theorem (`nls_glassey_blowup_c2_box`)**:
   given ANY `C²` solution `(a, b)` of `a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a`
   (`F' = f`, `F(0) = 0`, `∀ s ≥ 0, d f(s) s - (d + 2) F(s) ≥ 0`) on `[0, T] × pwBox lo hi`
   (`lo_i ≤ 0 ≤ hi_i`, `d = n + 1 ≥ 1`) with homogeneous Dirichlet BC `a = b = 0` on `∂Q`:
   - Automatically proves **exact Hamiltonian energy conservation `E(t) = E(0)`**
     (`nls_energy_density_id` + `box_time_integral_sub` + `box_div_eq_face_sum`);
   - Automatically proves **exact virial evolution `V(t) - V(0) = ∫₀ᵗ 4 I(s) ds`**
     (`nls_virial_first_deriv_id` + `box_time_integral_sub` + `box_div_eq_face_sum`);
   - Automatically proves **Kavian's bound `4 I(r) - 4 I(0) ≤ 16 E₀ r`**
     (`nls_virial_second_deriv_pointwise_id` + `schrodinger_flux_on_face` + `lo_i ≤ 0 ≤ hi_i`);
   - Integrates to `V(T) ≤ V(0) + 4 I(0) T + 8 E₀ T²` and proves `False` for `T > T*`!
2. **Direct integral-parabola blow-up helper (`glassey_parabola_blowup_from_integral`)**:
   reusable FTC contradiction from `V(T) - V(0) = ∫₀ᵀ 4 I(s) ds` and `4 I(r) ≤ 4 I(0) + 16 E₀ r`.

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
open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete

namespace OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyBoxTheorem

section CompleteNLSBlowUp

/-- **Reusable integral-form Glassey parabola blow-up contradiction**:
given `V(T) - V(0) = ∫₀ᵀ 4 I(s) ds`, `4 I(r) ≤ 4 I(0) + 16 E₀ r` on `[0, T]`, `E₀ < 0`,
`V(0) ≥ 0`, `V(T) ≥ 0`, and `T > T*`, derives `False` unconditionally!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem glassey_parabola_blowup_from_integral {T E₀ V₀ I₀ : ℝ}
    (hE₀ : E₀ < 0) (hV₀ : 0 ≤ V₀)
    (hT_gt : (4 * I₀ + Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) < T)
    {V I : ℝ → ℝ} (hinit : V 0 = V₀ ∧ I 0 = I₀)
    (hV_eq : V T - V 0 = ∫ s in (0 : ℝ)..T, 4 * I s)
    (hI_int : IntervalIntegrable I volume 0 T)
    (hI_le : ∀ r ∈ Icc 0 T, 4 * I r ≤ 4 * I 0 + 16 * E₀ * r)
    (hVT_nn : 0 ≤ V T) : False := by
  have hden : 0 < 16 * (-E₀) := by linarith
  have hdisc : 0 ≤ (4 * I₀) ^ 2 - 32 * E₀ * V₀ := by nlinarith
  have hTstar_nn : 0 ≤ (4 * I₀ + Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) := by
    refine div_nonneg ?_ hden.le
    have hsq : |4 * I₀| ≤ Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [neg_le_abs (4 * I₀), hsq]
  have hT_pos : 0 < T := lt_of_le_of_lt hTstar_nn hT_gt
  have hlin_int : IntervalIntegrable (fun r : ℝ ↦ 4 * I 0 + 16 * E₀ * r) volume 0 T :=
    intervalIntegrable_const.add ((continuous_id.intervalIntegrable 0 T).const_mul (16 * E₀))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hT_pos.le
    (hI_int.const_mul 4) hlin_int hI_le
  have hlin_val : ∫ r in (0 : ℝ)..T, (4 * I 0 + 16 * E₀ * r) = 4 * I 0 * T + 8 * E₀ * T ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ 4 * I 0 * r + 8 * E₀ * r ^ 2)
      (f' := fun r : ℝ ↦ 4 * I 0 + 16 * E₀ * r) (a := 0) (b := T)
      (fun r _ ↦ (((hasDerivAt_id r).const_mul (4 * I 0)).add
        ((hasDerivAt_pow 2 r).const_mul (8 * E₀))).congr_deriv (by ring))
      hlin_int
    linarith
  have hVT_le : V T ≤ V₀ + 4 * I₀ * T + 8 * E₀ * T ^ 2 := by
    rw [hinit.1] at hV_eq; rw [hinit.2] at hlin_val hmono; linarith [hV_eq, hmono, hlin_val]
  have hTmul : 4 * I₀ + Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀) < 16 * (-E₀) * T := by
    have := (div_lt_iff₀ hden).mp hT_gt; linarith
  have hneg : V₀ + 4 * I₀ * T + 8 * E₀ * T ^ 2 < 0 := by
    have hgt : Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀) < 16 * (-E₀) * T - 4 * I₀ := by linarith
    have hcomp : (4 * I₀) ^ 2 - 32 * E₀ * V₀ < (16 * (-E₀) * T - 4 * I₀) ^ 2 := by
      have := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hdisc] at this
    nlinarith
  linarith [hVT_nn, hVT_le, hneg]

/-- **Monolithic end-to-end `C²` focusing NLS Glassey–Kavian blow-up on star-shaped boxes**:
given ANY `C²` solution `(a, b)` of `a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a`
(`F' = f`, `F(0) = 0`, `∀ s ≥ 0, d f(s) s - (d + 2) F(s) ≥ 0`) on `[0, T] × pwBox lo hi`
(`lo_i ≤ 0 ≤ hi_i`, `d = n + 1 ≥ 1`) with homogeneous Dirichlet BC `a = b = 0` on `∂Q` and
negative initial energy `E₀ < 0`:
**automatically proves `hE_cons`, `hV_eq`, and `hI_le`, and concludes `False` for ALL `T > T*`!**
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_glassey_blowup_c2_box {n : ℕ} {lo hi : Fin (n + 1) → ℝ}
    (hlo : ∀ i, lo i ≤ 0) (hhi : ∀ i, 0 ≤ hi i)
    {T : ℝ} (hT : 0 ≤ T)
    {f F : ℝ → ℝ}
    (hf_c : ContinuousOn f (Set.Ici 0))
    (hF_deriv : ∀ s ∈ Set.Ici 0, HasDerivAt F (f s) s)
    (hF_zero : F 0 = 0)
    (hdefect : ∀ s ≥ 0, ((n + 1 : ℕ) : ℝ) * f s * s - (((n + 1 : ℕ) : ℝ) + 2) * F s ≥ 0)
    {a b at_ bt : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {da db dta dtb : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {d2a d2b : Fin (n + 1) → Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hpde_a : ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox lo hi,
      at_ t x = -(∑ i, d2b i i t x) - f (a t x ^ 2 + b t x ^ 2) * b t x)
    (hpde_b : ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox lo hi,
      bt t x = (∑ i, d2a i i t x) + f (a t x ^ 2 + b t x ^ 2) * a t x)
    (hsym_a : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.univ.pi fun i ↦ Icc (lo i) (hi i),
      ∀ i j, d2a i j t x = d2a j i t x)
    (hsym_b : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.univ.pi fun i ↦ Icc (lo i) (hi i),
      ∀ i j, d2b i j t x = d2b j i t x)
    -- Continuity on compact `[0, T] × Π [lo_i, hi_i]`:
    (ha_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ a z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hb_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ b z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hat_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ at_ z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hbt_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ bt z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hda_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ da i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hdb_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ db i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hdta_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dta i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hdtb_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dtb i z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hd2a_c : ∀ i j, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ d2a i j z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    (hd2b_c : ∀ i j, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ d2b i j z.1 z.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (lo i) (hi i)))
    -- Time derivatives:
    (hdt_a : ∀ x ∈ pwBox lo hi, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ a s x) (at_ t x) t)
    (hdt_b : ∀ x ∈ pwBox lo hi, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ b s x) (bt t x) t)
    (hdt_da : ∀ i, ∀ x ∈ pwBox lo hi, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ da i s x) (dta i t x) t)
    (hdt_db : ∀ i, ∀ x ∈ pwBox lo hi, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ db i s x) (dtb i t x) t)
    -- Space derivatives on every coordinate slice:
    (hdx_a : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i, ∀ r ∈ uIcc (lo i) (hi i),
      HasDerivAt (fun s ↦ a t (insertFace i s y)) (da i t (insertFace i r y)) r)
    (hdx_b : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i, ∀ r ∈ uIcc (lo i) (hi i),
      HasDerivAt (fun s ↦ b t (insertFace i s y)) (db i t (insertFace i r y)) r)
    (hdx_at : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i, ∀ r ∈ uIcc (lo i) (hi i),
      HasDerivAt (fun s ↦ at_ t (insertFace i s y)) (dta i t (insertFace i r y)) r)
    (hdx_bt : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i, ∀ r ∈ uIcc (lo i) (hi i),
      HasDerivAt (fun s ↦ bt t (insertFace i s y)) (dtb i t (insertFace i r y)) r)
    (hdx_da : ∀ i j t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi j, ∀ r ∈ uIcc (lo j) (hi j),
      HasDerivAt (fun s ↦ da i t (insertFace j s y)) (d2a i j t (insertFace j r y)) r)
    (hdx_db : ∀ i j t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi j, ∀ r ∈ uIcc (lo j) (hi j),
      HasDerivAt (fun s ↦ db i t (insertFace j s y)) (d2b i j t (insertFace j r y)) r)
    -- Homogeneous Dirichlet BC `a = b = a_t = b_t = 0` and tangential derivatives on `∂Q`:
    (hbc_ab : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i,
      a t (insertFace i (lo i) y) = 0 ∧ a t (insertFace i (hi i) y) = 0 ∧
      b t (insertFace i (lo i) y) = 0 ∧ b t (insertFace i (hi i) y) = 0)
    (hbc_abt : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox lo hi i,
      at_ t (insertFace i (lo i) y) = 0 ∧ at_ t (insertFace i (hi i) y) = 0 ∧
      bt t (insertFace i (lo i) y) = 0 ∧ bt t (insertFace i (hi i) y) = 0)
    (hbc_tang : ∀ i j, j ≠ i → ∀ t ∈ Icc 0 T, ∀ y ∈ faceBox lo hi i,
      da j t (insertFace i (lo i) y) = 0 ∧ da j t (insertFace i (hi i) y) = 0 ∧
      db j t (insertFace i (lo i) y) = 0 ∧ db j t (insertFace i (hi i) y) = 0)
    -- Negative initial energy and existence past the sharp Glassey blow-up time `T*`:
    (hE0_neg :
      let E₀ : ℝ := (1 / 2 : ℝ) * ∫ x in pwBox lo hi,
        (((∑ i, da i 0 x ^ 2) + (∑ i, db i 0 x ^ 2)) - F (a 0 x ^ 2 + b 0 x ^ 2))
      E₀ < 0)
    (hT_gt :
      let V₀ : ℝ := ∫ x in pwBox lo hi, (∑ j, x j ^ 2) * (a 0 x ^ 2 + b 0 x ^ 2)
      let I₀ : ℝ := ∫ x in pwBox lo hi, ∑ j, x j * (a 0 x * db j 0 x - b 0 x * da j 0 x)
      let E₀ : ℝ := (1 / 2 : ℝ) * ∫ x in pwBox lo hi,
        (((∑ i, da i 0 x ^ 2) + (∑ i, db i 0 x ^ 2)) - F (a 0 x ^ 2 + b 0 x ^ 2))
      (4 * I₀ + Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) < T) :
    False := by
  have hab : ∀ i : Fin (n + 1), lo i ≤ hi i := fun i ↦ (hlo i).trans (hhi i)
  let Kx : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i ↦ Icc (lo i) (hi i)
  let Kt : Set ℝ := Icc 0 T
  let Kst : Set (ℝ × (Fin (n + 1) → ℝ)) := Kt ×ˢ Kx
  have hKst_cpt : IsCompact Kst :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hKx_cpt : IsCompact Kx := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQ_sub : pwBox lo hi ⊆ Kx := Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  have hI_prod : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst → ∀ t ∈ Icc 0 T,
      Integrable g ((volume.restrict (Ioc 0 t)).prod (volume.restrict (pwBox lo hi))) :=
    fun g hg t ht ↦ by
      rw [Measure.prod_restrict]
      exact (hg.integrableOn_compact hKst_cpt).mono_set
        (Set.prod_mono (fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩) hQ_sub)
  have hI_x : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst → ∀ t ∈ Icc 0 T,
      IntegrableOn (fun x ↦ g (t, x)) (pwBox lo hi) volume := fun g hg t ht ↦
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
      ∀ t ∈ Icc 0 T, ∀ i, ∀ y ∈ faceBox lo hi i,
        IntervalIntegrable (fun s ↦ g (t, insertFace i s y)) volume (lo i) (hi i) :=
    fun g hg t ht i y hy ↦ by
      have hmem : ∀ s ∈ Icc (lo i) (hi i), insertFace i s y ∈ Kx := fun s hs k _ ↦ by
        refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs
        · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
            Ioc_subset_Icc_self (hy m trivial)
      exact (hg.comp (continuous_const.prodMk (hc_ins i y)).continuousOn
        fun s hs ↦ ⟨ht, hmem s hs⟩).intervalIntegrable_of_Icc (hab i)
  have hI_tslice : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst →
      ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox lo hi,
        IntervalIntegrable (fun s ↦ g (s, x)) volume 0 t := fun g hg t ht x hx ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hQ_sub hx⟩).intervalIntegrable_of_Icc ht.1
  let dℝ : ℝ := ((n + 1 : ℕ) : ℝ)
  let sFun : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ a t x ^ 2 + b t x ^ 2
  let r2 : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∑ j, x j ^ 2
  let Ma : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ ∑ j, x j * da j t x
  let Mb : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ ∑ j, x j * db j t x
  let gSq : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ (∑ j, da j t x ^ 2) + (∑ j, db j t x ^ 2)
  let eDens : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ (1 / 2 : ℝ) * (gSq t x - F (sFun t x))
  let vDens : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ r2 x * sFun t x
  let iDens : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ ∑ j, x j * (a t x * db j t x - b t x * da j t x)
  let E : ℝ → ℝ := fun t ↦ ∫ x in pwBox lo hi, eDens t x
  let V : ℝ → ℝ := fun t ↦ ∫ x in pwBox lo hi, vDens t x
  let I : ℝ → ℝ := fun t ↦ ∫ x in pwBox lo hi, iDens t x
  have hs_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ sFun z.1 z.2) Kst :=
    (ha_c.pow 2).add (hb_c.pow 2)
  have hf_comp_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ f (sFun z.1 z.2)) Kst :=
    hf_c.comp hs_c fun _ _ ↦ by exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF_c : ContinuousOn F (Set.Ici 0) :=
    fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt
  have hF_comp_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ F (sFun z.1 z.2)) Kst :=
    hF_c.comp hs_c fun _ _ ↦ by exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr2_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ r2 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp continuous_snd).pow 2).continuousOn
  have hMa_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ Ma z.1 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).continuousOn.mul (hda_c j)
  have hMb_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ Mb z.1 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).continuousOn.mul (hdb_c j)
  have hgSq_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ gSq z.1 z.2) Kst :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦ (hda_c j).pow 2).add
      (continuousOn_finsetSum Finset.univ fun j _ ↦ (hdb_c j).pow 2)
  have he_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ eDens z.1 z.2) Kst :=
    continuousOn_const.mul (hgSq_c.sub hF_comp_c)
  have hv_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ vDens z.1 z.2) Kst :=
    hr2_c.mul hs_c
  have hi_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ iDens z.1 z.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).continuousOn.mul
        ((ha_c.mul (hdb_c j)).sub (hb_c.mul (hda_c j)))
  -- 1. Automatic exact Hamiltonian energy conservation: `E t = E 0`.
  have hE_cons : ∀ t ∈ Icc 0 T, E t = E 0 := fun t ht ↦ by
    let de : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
      (∑ i, (da i s x * dta i s x + db i s x * dtb i s x)) -
        f (sFun s x) * (a s x * at_ s x + b s x * bt s x)
    have hde_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ de z.1 z.2) Kst :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hda_c i).mul (hdta_c i)).add ((hdb_c i).mul (hdtb_c i))).sub
        (hf_comp_c.mul ((ha_c.mul hat_c).add (hb_c.mul hbt_c)))
    have hsub := box_time_integral_sub (g := eDens) ht.1
      (hI_x _ he_c 0 ⟨le_rfl, hT⟩) (hI_x _ he_c t ht) (hI_prod _ hde_c t ht)
      (fun x hx s hs ↦ by
        have hsT : s ∈ uIcc 0 T := by
          rw [uIcc_of_le ht.1] at hs; rw [uIcc_of_le hT]; exact ⟨hs.1, hs.2.trans ht.2⟩
        have h1 : HasDerivAt (fun r ↦ ∑ i, da i r x ^ 2)
            (∑ i, 2 * da i s x * dta i s x) s :=
          HasDerivAt.fun_sum fun i _ ↦ ((hdt_da i x hx s hsT).pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun r ↦ ∑ i, db i r x ^ 2)
            (∑ i, 2 * db i s x * dtb i s x) s :=
          HasDerivAt.fun_sum fun i _ ↦ ((hdt_db i x hx s hsT).pow 2).congr_deriv (by ring)
        have hs_d : HasDerivAt (fun r ↦ sFun r x) (2 * (a s x * at_ s x + b s x * bt s x)) s :=
          (((hdt_a x hx s hsT).pow 2).add ((hdt_b x hx s hsT).pow 2)).congr_deriv (by ring)
        have hFd : HasDerivAt (fun r ↦ F (sFun r x))
            (f (sFun s x) * (2 * (a s x * at_ s x + b s x * bt s x))) s :=
          (hF_deriv (sFun s x) (by exact add_nonneg (sq_nonneg _) (sq_nonneg _))).comp s hs_d
        exact (((h1.add h2).sub hFd).const_mul (1 / 2 : ℝ)).congr_deriv (by
          dsimp only [de]
          have hs1 : ∑ i, 2 * da i s x * dta i s x = 2 * ∑ i, da i s x * dta i s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hs2 : ∑ i, 2 * db i s x * dtb i s x = 2 * ∑ i, db i s x * dtb i s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs1, hs2, Finset.sum_add_distrib]; ring))
      (fun x hx ↦ hI_tslice _ hde_c t ht x hx)
    have hzero : ∀ s ∈ uIcc 0 t, ∫ x in pwBox lo hi, de s x = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hde_eq : ∀ x ∈ pwBox lo hi, de s x = ∑ i,
          (dta i s x * da i s x + at_ s x * d2a i i s x +
            (dtb i s x * db i s x + bt s x * d2b i i s x)) := fun x hx ↦
        nls_energy_density_id _ _ _ _ _ (fun i ↦ da i s x) (fun i ↦ db i s x)
          (fun i ↦ dta i s x) (fun i ↦ dtb i s x) (fun i ↦ d2a i i s x) (fun i ↦ d2b i i s x)
          (hpde_a s hsT x hx) (hpde_b s hsT x hx)
      have hde_int : ∫ x in pwBox lo hi, de s x = ∫ x in pwBox lo hi, ∑ i,
          (dta i s x * da i s x + at_ s x * d2a i i s x +
            (dtb i s x * db i s x + bt s x * d2b i i s x)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hde_eq
      rw [hde_int]
      have hdF_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
          dta i z.1 z.2 * da i z.1 z.2 + at_ z.1 z.2 * d2a i i z.1 z.2 +
            (dtb i z.1 z.2 * db i z.1 z.2 + bt z.1 z.2 * d2b i i z.1 z.2)) Kst := fun i ↦
        (((hdta_c i).mul (hda_c i)).add (hat_c.mul (hd2a_c i i))).add
          (((hdtb_c i).mul (hdb_c i)).add (hbt_c.mul (hd2b_c i i)))
      rw [box_div_eq_face_sum hab
        (F := fun i x ↦ at_ s x * da i s x + bt s x * db i s x)
        (dF := fun i x ↦ dta i s x * da i s x + at_ s x * d2a i i s x +
          (dtb i s x * db i s x + bt s x * d2b i i s x))
        (fun i ↦ hI_x _ (hdF_c i) s hsT)
        (fun i y hy r hr ↦ ((hdx_at i s hsT y hy r hr).mul (hdx_da i i s hsT y hy r hr)).add
          ((hdx_bt i s hsT y hy r hr).mul (hdx_db i i s hsT y hy r hr)))
        (fun i y hy ↦ hI_slice _ (hdF_c i) s hsT i y hy)]
      refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hb := hbc_abt i s hsT y hy
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; ring
    have hint0 : ∫ s in (0 : ℝ)..t, ∫ x in pwBox lo hi, de s x = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t)
        fun s hs ↦ hzero s hs
      rw [hc, intervalIntegral.integral_zero]
    linarith [hsub, hint0]
  -- 2. Automatic exact virial first-derivative evolution: `V T - V 0 = ∫₀ᵀ 4 I(s) ds`.
  have hV_eq : V T - V 0 = ∫ s in (0 : ℝ)..T, 4 * I s := by
    let dv : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
      2 * r2 x * (a s x * at_ s x + b s x * bt s x)
    have hdv_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dv z.1 z.2) Kst :=
      (continuousOn_const.mul hr2_c).mul ((ha_c.mul hat_c).add (hb_c.mul hbt_c))
    have hsub := box_time_integral_sub (g := vDens) hT
      (hI_x _ hv_c 0 ⟨le_rfl, hT⟩) (hI_x _ hv_c T ⟨hT, le_rfl⟩) (hI_prod _ hdv_c T ⟨hT, le_rfl⟩)
      (fun x hx s hs ↦ by
        have hs_d : HasDerivAt (fun r ↦ sFun r x) (2 * (a s x * at_ s x + b s x * bt s x)) s :=
          (((hdt_a x hx s hs).pow 2).add ((hdt_b x hx s hs).pow 2)).congr_deriv (by ring)
        exact (hs_d.const_mul (r2 x)).congr_deriv (by dsimp only [dv]; ring))
      (fun x hx ↦ hI_tslice _ hdv_c T ⟨hT, le_rfl⟩ x hx)
    have hper_s : ∀ s ∈ uIcc 0 T, ∫ x in pwBox lo hi, dv s x = 4 * I s := fun s hs ↦ by
      rw [uIcc_of_le hT] at hs
      let Fv : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦
        2 * r2 x * (b s x * da i s x - a s x * db i s x)
      let dFv : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦
        4 * x i * (b s x * da i s x - a s x * db i s x) +
          2 * r2 x * (db i s x * da i s x + b s x * d2a i i s x -
            (da i s x * db i s x + a s x * d2b i i s x))
      have hdiv_zero : ∫ x in pwBox lo hi, ∑ i, dFv i x = 0 := by
        rw [box_div_eq_face_sum hab (F := Fv) (dF := dFv)
          (fun i ↦ by
            have hc : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
                4 * z.2 i * (b z.1 z.2 * da i z.1 z.2 - a z.1 z.2 * db i z.1 z.2) +
                  2 * r2 z.2 * (db i z.1 z.2 * da i z.1 z.2 + b z.1 z.2 * d2a i i z.1 z.2 -
                    (da i z.1 z.2 * db i z.1 z.2 + a z.1 z.2 * d2b i i z.1 z.2))) Kst :=
              ((continuousOn_const.mul
                ((continuous_apply i).comp continuous_snd).continuousOn).mul
                ((hb_c.mul (hda_c i)).sub (ha_c.mul (hdb_c i)))).add
                ((continuousOn_const.mul hr2_c).mul
                  ((((hdb_c i).mul (hda_c i)).add (hb_c.mul (hd2a_c i i))).sub
                    (((hda_c i).mul (hdb_c i)).add (ha_c.mul (hd2b_c i i)))))
            exact hI_x _ hc s hs)
          (fun i y hy r hr ↦ by
            have hcoord : HasDerivAt (fun ξ ↦ insertFace i ξ y i) 1 r := by
              have hce : (fun ξ ↦ insertFace i ξ y i) = id :=
                funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hce]; exact hasDerivAt_id r
            have hr2_d : HasDerivAt (fun ξ ↦ 2 * r2 (insertFace i ξ y))
                (4 * insertFace i r y i) r := by
              have hsum_d : HasDerivAt (fun ξ ↦ ∑ j, insertFace i ξ y j ^ 2)
                  (∑ j, if j = i then 2 * insertFace i r y i else 0) r :=
                HasDerivAt.fun_sum fun j _ ↦ by
                  by_cases hj : j = i
                  · subst hj
                    exact (hcoord.pow 2).congr_deriv (by simp only [↓reduceIte]; ring)
                  · have hce : (fun ξ ↦ insertFace i ξ y j ^ 2) =
                        fun _ ↦ insertFace i r y j ^ 2 := funext fun _ ↦ by
                      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
                      simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                    rw [hce]; simp only [hj, ↓reduceIte]; exact hasDerivAt_const r _
              exact (hsum_d.const_mul 2).congr_deriv (by simp; ring)
            have hfl := ((hdx_b i s hs y hy r hr).mul (hdx_da i i s hs y hy r hr)).sub
              ((hdx_a i s hs y hy r hr).mul (hdx_db i i s hs y hy r hr))
            exact (hr2_d.mul hfl).congr_deriv (by
              dsimp only [dFv, Pi.sub_apply, Pi.mul_apply]))
          (fun i y hy ↦ by
            have hc : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦
                4 * z.2 i * (b z.1 z.2 * da i z.1 z.2 - a z.1 z.2 * db i z.1 z.2) +
                  2 * r2 z.2 * (db i z.1 z.2 * da i z.1 z.2 + b z.1 z.2 * d2a i i z.1 z.2 -
                    (da i z.1 z.2 * db i z.1 z.2 + a z.1 z.2 * d2b i i z.1 z.2))) Kst :=
              ((continuousOn_const.mul
                ((continuous_apply i).comp continuous_snd).continuousOn).mul
                ((hb_c.mul (hda_c i)).sub (ha_c.mul (hdb_c i)))).add
                ((continuousOn_const.mul hr2_c).mul
                  ((((hdb_c i).mul (hda_c i)).add (hb_c.mul (hd2a_c i i))).sub
                    (((hda_c i).mul (hdb_c i)).add (ha_c.mul (hd2b_c i i)))))
            exact hI_slice _ hc s hs i y hy)]
        refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hb := hbc_ab i s hs y hy
        dsimp only [Fv]
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; ring
      have hpw : ∀ x ∈ pwBox lo hi, dv s x = 4 * iDens s x + ∑ i, dFv i x := fun x hx ↦
        nls_virial_first_deriv_id _ _ _ _ _ x (fun i ↦ da i s x) (fun i ↦ db i s x)
          (fun i ↦ d2a i i s x) (fun i ↦ d2b i i s x) (hpde_a s hs x hx) (hpde_b s hs x hx)
      have hI_dFv : IntegrableOn (fun x ↦ ∑ i, dFv i x) (pwBox lo hi) volume :=
        hI_x (fun z ↦ ∑ i,
          (4 * z.2 i * (b z.1 z.2 * da i z.1 z.2 - a z.1 z.2 * db i z.1 z.2) +
            2 * r2 z.2 * (db i z.1 z.2 * da i z.1 z.2 + b z.1 z.2 * d2a i i z.1 z.2 -
              (da i z.1 z.2 * db i z.1 z.2 + a z.1 z.2 * d2b i i z.1 z.2))))
          (continuousOn_finsetSum Finset.univ fun i _ ↦
            ((continuousOn_const.mul
              ((continuous_apply i).comp continuous_snd).continuousOn).mul
              ((hb_c.mul (hda_c i)).sub (ha_c.mul (hdb_c i)))).add
              ((continuousOn_const.mul hr2_c).mul
                ((((hdb_c i).mul (hda_c i)).add (hb_c.mul (hd2a_c i i))).sub
                  (((hda_c i).mul (hdb_c i)).add (ha_c.mul (hd2b_c i i)))))) s hs
      have hI_4i : IntegrableOn (fun x ↦ 4 * iDens s x) (pwBox lo hi) volume :=
        (hI_x _ hi_c s hs).const_mul 4
      have hdv_eq : ∫ x in pwBox lo hi, dv s x =
          ∫ x in pwBox lo hi, (4 * iDens s x + ∑ i, dFv i x) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpw
      rw [hdv_eq, integral_add hI_4i hI_dFv, integral_const_mul, hdiv_zero, add_zero]
    rw [hsub]
    exact intervalIntegral.integral_congr hper_s
  -- 3. Automatic Kavian–Glassey bound: `4 I r ≤ 4 I 0 + 16 E 0 * r` for all `r ∈ [0, T]`.
  have hI_le : ∀ r ∈ Icc 0 T, 4 * I r ≤ 4 * I 0 + 16 * E 0 * r := fun r hr ↦ by
    let dtI_pt : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
      at_ s x * Mb s x + a s x * (∑ j, x j * dtb j s x) -
        (bt s x * Ma s x + b s x * (∑ j, x j * dta j s x))
    let FLin : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      x i * (b s x * at_ s x - a s x * bt s x - gSq s x) +
        2 * (da i s x * Ma s x + db i s x * Mb s x) +
        dℝ * (a s x * da i s x + b s x * db i s x)
    let dFLin : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      (b s x * at_ s x - a s x * bt s x - gSq s x) +
        x i * ((db i s x * at_ s x + b s x * dta i s x -
          da i s x * bt s x - a s x * dtb i s x) -
          2 * ((∑ j, da j s x * d2a i j s x) + (∑ j, db j s x * d2b i j s x))) +
        2 * (d2a i i s x * Ma s x + da i s x * (da i s x + ∑ j, x j * d2a i j s x) +
          d2b i i s x * Mb s x + db i s x * (db i s x + ∑ j, x j * d2b i j s x)) +
        dℝ * (da i s x ^ 2 + a s x * d2a i i s x + db i s x ^ 2 + b s x * d2b i i s x)
    let FXF : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      x i * F (sFun s x)
    let dFXF : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      F (sFun s x) + x i * f (sFun s x) * (2 * a s x * da i s x + 2 * b s x * db i s x)
    have hdtI_c : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dtI_pt z.1 z.2) Kst :=
      ((hat_c.mul hMb_c).add (ha_c.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).continuousOn.mul (hdtb_c j)))).sub
      ((hbt_c.mul hMa_c).add (hb_c.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).continuousOn.mul (hdta_c j))))
    have hdFLin_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dFLin i z.1 z.2) Kst :=
      fun i ↦
        ((((hb_c.mul hat_c).sub (ha_c.mul hbt_c)).sub hgSq_c).add
          (((continuous_apply i).comp continuous_snd).continuousOn.mul
            (((((hdb_c i).mul hat_c).add (hb_c.mul (hdta_c i))).sub
              ((hda_c i).mul hbt_c)).sub (ha_c.mul (hdtb_c i)) |>.sub
              (continuousOn_const.mul ((continuousOn_finsetSum Finset.univ fun j _ ↦
                  (hda_c j).mul (hd2a_c i j)).add
                (continuousOn_finsetSum Finset.univ fun j _ ↦
                  (hdb_c j).mul (hd2b_c i j))))))).add
          (continuousOn_const.mul (((((hd2a_c i i).mul hMa_c).add ((hda_c i).mul
            ((hda_c i).add (continuousOn_finsetSum Finset.univ fun j _ ↦
              ((continuous_apply j).comp continuous_snd).continuousOn.mul (hd2a_c i j))))).add
            ((hd2b_c i i).mul hMb_c)).add ((hdb_c i).mul
            ((hdb_c i).add (continuousOn_finsetSum Finset.univ fun j _ ↦
              ((continuous_apply j).comp continuous_snd).continuousOn.mul (hd2b_c i j)))))) |>.add
          (continuousOn_const.mul (((((hda_c i).pow 2).add (ha_c.mul (hd2a_c i i))).add
            ((hdb_c i).pow 2)).add (hb_c.mul (hd2b_c i i))))
    have hdFXF_c : ∀ i, ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) ↦ dFXF i z.1 z.2) Kst :=
      fun i ↦
        hF_comp_c.add ((((continuous_apply i).comp continuous_snd).continuousOn.mul hf_comp_c).mul
          (((continuousOn_const.mul ha_c).mul (hda_c i)).add
            ((continuousOn_const.mul hb_c).mul (hdb_c i))))
    have hI_sub := box_time_integral_sub (g := iDens) hr.1
      (hI_x _ hi_c 0 ⟨le_rfl, hT⟩) (hI_x _ hi_c r hr) (hI_prod _ hdtI_c r hr)
      (fun x hx s hs ↦ by
        have hsT : s ∈ uIcc 0 T := by
          rw [uIcc_of_le hr.1] at hs; rw [uIcc_of_le hT]; exact ⟨hs.1, hs.2.trans hr.2⟩
        have hsum_d : HasDerivAt (fun τ ↦ iDens τ x)
            (∑ j, x j * ((at_ s x * db j s x + a s x * dtb j s x) -
              (bt s x * da j s x + b s x * dta j s x))) s :=
          HasDerivAt.fun_sum fun j _ ↦
            (((hdt_a x hx s hsT).mul (hdt_db j x hx s hsT)).sub
              ((hdt_b x hx s hsT).mul (hdt_da j x hx s hsT))).const_mul (x j)
        exact hsum_d.congr_deriv (by
          dsimp only [dtI_pt, Ma, Mb]
          simp_rw [mul_sub, mul_add]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring))
      (fun x hx ↦ hI_tslice _ hdtI_c r hr x hx)
    have hper_s : ∀ s ∈ Icc 0 r, 4 * ∫ x in pwBox lo hi, dtI_pt s x ≤ 16 * E 0 := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
      -- Kavian boundary term is nonnegative since `lo_i ≤ 0 ≤ hi_i`.
      have hdiv_lin_nn : 0 ≤ ∫ x in pwBox lo hi, ∑ i, dFLin i s x := by
        rw [box_div_eq_face_sum hab (F := fun i x ↦ FLin i s x) (dF := fun i x ↦ dFLin i s x)
          (fun i ↦ hI_x _ (hdFLin_c i) s hsT)
          (fun i y hy q hq ↦ by
            have hqI : q ∈ Icc (lo i) (hi i) := by rwa [uIcc_of_le (hab i)] at hq
            have hmem_qy : insertFace i q y ∈ Kx := fun k _ ↦ by
              refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
              · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hqI
              · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
                  Ioc_subset_Icc_self (hy m trivial)
            have hdm : HasDerivAt (fun ξ ↦ insertFace i ξ y i) 1 q := by
              have hce : (fun ξ ↦ insertFace i ξ y i) = id :=
                funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hce]; exact hasDerivAt_id q
            have hdM_gen : ∀ (df : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
                (d2f : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ),
                (∀ j, HasDerivAt (fun ξ ↦ df j (insertFace i ξ y))
                  (d2f j i (insertFace i q y)) q) →
                HasDerivAt (fun ξ ↦ ∑ j, insertFace i ξ y j * df j (insertFace i ξ y))
                  (df i (insertFace i q y) +
                    ∑ j, insertFace i q y j * d2f j i (insertFace i q y)) q :=
              fun df d2f hdx ↦ by
                have hsum_d : HasDerivAt
                    (fun ξ ↦ ∑ j, insertFace i ξ y j * df j (insertFace i ξ y))
                    (∑ j, ((if j = i then (1 : ℝ) else 0) * df j (insertFace i q y) +
                      insertFace i q y j * d2f j i (insertFace i q y))) q :=
                  HasDerivAt.fun_sum fun j _ ↦ by
                    have hcoord : HasDerivAt (fun ξ ↦ insertFace i ξ y j)
                        (if j = i then 1 else 0) q := by
                      by_cases hj : j = i
                      · subst hj; simpa only [↓reduceIte] using hdm
                      · have hce : (fun ξ ↦ insertFace i ξ y j) =
                            fun _ ↦ insertFace i q y j := funext fun _ ↦ by
                          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
                          simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                        rw [hce]; simp only [hj, ↓reduceIte]; exact hasDerivAt_const q _
                    exact hcoord.mul (hdx j)
                exact hsum_d.congr_deriv (by rw [Finset.sum_add_distrib]; simp)
            have hMa_d := hdM_gen (fun j ↦ da j s) (fun j k ↦ d2a j k s)
              (fun j ↦ hdx_da j i s hsT y hy q hq)
            have hMb_d := hdM_gen (fun j ↦ db j s) (fun j k ↦ d2b j k s)
              (fun j ↦ hdx_db j i s hsT y hy q hq)
            have hgSq_d : HasDerivAt (fun ξ ↦ gSq s (insertFace i ξ y))
                (2 * ((∑ j, da j s (insertFace i q y) * d2a i j s (insertFace i q y)) +
                  (∑ j, db j s (insertFace i q y) * d2b i j s (insertFace i q y)))) q := by
              have h1 : HasDerivAt (fun ξ ↦ ∑ j, da j s (insertFace i ξ y) ^ 2)
                  (∑ j, 2 * da j s (insertFace i q y) * d2a j i s (insertFace i q y)) q :=
                HasDerivAt.fun_sum fun j _ ↦
                  ((hdx_da j i s hsT y hy q hq).pow 2).congr_deriv (by ring)
              have h2 : HasDerivAt (fun ξ ↦ ∑ j, db j s (insertFace i ξ y) ^ 2)
                  (∑ j, 2 * db j s (insertFace i q y) * d2b j i s (insertFace i q y)) q :=
                HasDerivAt.fun_sum fun j _ ↦
                  ((hdx_db j i s hsT y hy q hq).pow 2).congr_deriv (by ring)
              exact (h1.add h2).congr_deriv (by
                have hs1 : ∑ j, 2 * da j s (insertFace i q y) * d2a j i s (insertFace i q y) =
                    2 * ∑ j, da j s (insertFace i q y) * d2a i j s (insertFace i q y) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                    rw [hsym_a s hsT _ hmem_qy j i]; ring
                have hs2 : ∑ j, 2 * db j s (insertFace i q y) * d2b j i s (insertFace i q y) =
                    2 * ∑ j, db j s (insertFace i q y) * d2b i j s (insertFace i q y) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                    rw [hsym_b s hsT _ hmem_qy j i]; ring
                rw [hs1, hs2]; ring)
            have ht1 := hdm.mul
              ((((hdx_b i s hsT y hy q hq).mul (hdx_at i s hsT y hy q hq)).sub
                ((hdx_a i s hsT y hy q hq).mul (hdx_bt i s hsT y hy q hq))).sub hgSq_d)
            have ht2 := (((hdx_da i i s hsT y hy q hq).mul hMa_d).add
              ((hdx_db i i s hsT y hy q hq).mul hMb_d)).const_mul 2
            have ht3 := (((hdx_a i s hsT y hy q hq).mul (hdx_da i i s hsT y hy q hq)).add
              ((hdx_b i s hsT y hy q hq).mul (hdx_db i i s hsT y hy q hq))).const_mul dℝ
            exact ((ht1.add ht2).add ht3).congr_deriv (by
              dsimp only [dFLin, Ma, Mb, gSq]
              have hsa : ∑ j, insertFace i q y j * d2a j i s (insertFace i q y) =
                  ∑ j, insertFace i q y j * d2a i j s (insertFace i q y) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hsym_a s hsT _ hmem_qy j i]
              have hsb : ∑ j, insertFace i q y j * d2b j i s (insertFace i q y) =
                  ∑ j, insertFace i q y j * d2b i j s (insertFace i q y) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hsym_b s hsT _ hmem_qy j i]
              dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
              rw [hsa, hsb]; ring))
          (fun i y hy ↦ hI_slice _ (hdFLin_c i) s hsT i y hy)]
        refine Finset.sum_nonneg fun i _ ↦
          setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y hy ↦ ?_
        have hba := hbc_ab i s hsT y hy
        have hbat := hbc_abt i s hsT y hy
        have hbF := schrodinger_flux_on_face i (fun j ↦ insertFace i (hi i) y j)
          (fun j ↦ da j s (insertFace i (hi i) y)) (fun j ↦ db j s (insertFace i (hi i) y))
          (a s (insertFace i (hi i) y)) (b s (insertFace i (hi i) y))
          (at_ s (insertFace i (hi i) y)) (bt s (insertFace i (hi i) y))
          hba.2.1 hba.2.2.2 hbat.2.1 hbat.2.2.2
          (fun j hj ↦ (hbc_tang i j hj s hsT y hy).2.1)
          (fun j hj ↦ (hbc_tang i j hj s hsT y hy).2.2.2)
        have haF := schrodinger_flux_on_face i (fun j ↦ insertFace i (lo i) y j)
          (fun j ↦ da j s (insertFace i (lo i) y)) (fun j ↦ db j s (insertFace i (lo i) y))
          (a s (insertFace i (lo i) y)) (b s (insertFace i (lo i) y))
          (at_ s (insertFace i (lo i) y)) (bt s (insertFace i (lo i) y))
          hba.1 hba.2.2.1 hbat.1 hbat.2.2.1
          (fun j hj ↦ (hbc_tang i j hj s hsT y hy).1)
          (fun j hj ↦ (hbc_tang i j hj s hsT y hy).2.2.1)
        have hmhi : insertFace i (hi i) y i = hi i := by
          simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hmlo : insertFace i (lo i) y i = lo i := by
          simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
        dsimp only [FLin, Ma, Mb, gSq, dℝ] at hbF haF ⊢
        rw [hbF, haF, hmhi, hmlo]
        nlinarith [hlo i, hhi i, sq_nonneg (da i s (insertFace i (hi i) y)),
          sq_nonneg (db i s (insertFace i (hi i) y)),
          sq_nonneg (da i s (insertFace i (lo i) y)),
          sq_nonneg (db i s (insertFace i (lo i) y))]
      -- Nonlinear divergence flux vanishes identically since `F(0) = 0` and `a = b = 0` on `∂Q`.
      have hdiv_xf_zero : ∫ x in pwBox lo hi, ∑ i, dFXF i s x = 0 := by
        rw [box_div_eq_face_sum hab (F := fun i x ↦ FXF i s x) (dF := fun i x ↦ dFXF i s x)
          (fun i ↦ hI_x _ (hdFXF_c i) s hsT)
          (fun i y hy q hq ↦ by
            have hdm : HasDerivAt (fun ξ ↦ insertFace i ξ y i) 1 q := by
              have hce : (fun ξ ↦ insertFace i ξ y i) = id :=
                funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hce]; exact hasDerivAt_id q
            have hs_d : HasDerivAt (fun ξ ↦ sFun s (insertFace i ξ y))
                (2 * a s (insertFace i q y) * da i s (insertFace i q y) +
                  2 * b s (insertFace i q y) * db i s (insertFace i q y)) q :=
              (((hdx_a i s hsT y hy q hq).pow 2).add
                ((hdx_b i s hsT y hy q hq).pow 2)).congr_deriv (by ring)
            have hFd := (hF_deriv (sFun s (insertFace i q y))
              (by exact add_nonneg (sq_nonneg _) (sq_nonneg _))).comp q hs_d
            exact (hdm.mul hFd).congr_deriv (by dsimp only [dFXF, Function.comp_apply]; ring))
          (fun i y hy ↦ hI_slice _ (hdFXF_c i) s hsT i y hy)]
        refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hba := hbc_ab i s hsT y hy
        dsimp only [FXF, sFun]
        rw [hba.1, hba.2.1, hba.2.2.1, hba.2.2.2]
        simp [hF_zero]
      -- Combine pointwise identity and integrate over `Q`.
      have hpw_le : ∀ x ∈ pwBox lo hi,
          4 * (dtI_pt s x + (∑ i, dFLin i s x) + (∑ i, dFXF i s x)) ≤ 16 * eDens s x :=
        fun x hx ↦ by
          have hid := nls_virial_second_deriv_pointwise_id
            (a s x) (b s x) (at_ s x) (bt s x) (f (sFun s x)) (F (sFun s x))
            x (fun i ↦ da i s x) (fun i ↦ db i s x) (fun i ↦ dta i s x) (fun i ↦ dtb i s x)
            (fun i j ↦ d2a i j s x) (fun i j ↦ d2b i j s x)
            (hpde_a s hsT x hx) (hpde_b s hsT x hx)
            (hsym_a s hsT x (hQ_sub hx)) (hsym_b s hsT x (hQ_sub hx))
          have hdef := nls_virial_energy_defect_id (d := n + 1) (gSq s x)
            (f (sFun s x)) (F (sFun s x)) (sFun s x)
          have hds := hdefect (sFun s x) (by dsimp only [sFun]; positivity)
          dsimp only [dtI_pt, dFLin, dFXF, Ma, Mb, gSq, sFun, eDens, dℝ] at hid hdef ⊢
          linarith
      have hI_dlin : IntegrableOn (fun x ↦ ∑ i, dFLin i s x) (pwBox lo hi) volume :=
        hI_x (fun z ↦ ∑ i, dFLin i z.1 z.2)
          (continuousOn_finsetSum Finset.univ fun i _ ↦ hdFLin_c i) s hsT
      have hI_dxf : IntegrableOn (fun x ↦ ∑ i, dFXF i s x) (pwBox lo hi) volume :=
        hI_x (fun z ↦ ∑ i, dFXF i z.1 z.2)
          (continuousOn_finsetSum Finset.univ fun i _ ↦ hdFXF_c i) s hsT
      have hI_dtI : IntegrableOn (fun x ↦ dtI_pt s x) (pwBox lo hi) volume :=
        hI_x _ hdtI_c s hsT
      have hI_12 : IntegrableOn (fun x ↦ dtI_pt s x + ∑ i, dFLin i s x) (pwBox lo hi) volume :=
        hI_dtI.add hI_dlin
      have hI_123 : IntegrableOn
          (fun x ↦ (dtI_pt s x + ∑ i, dFLin i s x) + ∑ i, dFXF i s x) (pwBox lo hi) volume :=
        hI_12.add hI_dxf
      have hmono := setIntegral_mono_on (hI_123.const_mul 4) ((hI_x _ he_c s hsT).const_mul 16)
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpw_le
      rw [integral_const_mul, integral_const_mul,
        integral_add hI_12 hI_dxf, integral_add hI_dtI hI_dlin,
        hdiv_xf_zero, add_zero] at hmono
      have hEs : ∫ x in pwBox lo hi, eDens s x = E 0 := hE_cons s hsT
      linarith [hmono, hdiv_lin_nn, hEs]
    have hdtI_int : IntervalIntegrable (fun s ↦ 4 * ∫ x in pwBox lo hi, dtI_pt s x) volume 0 r :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (hI_prod _ hdtI_c r hr).integral_prod_left).const_mul 4
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hr.1 hdtI_int
      intervalIntegrable_const fun s hs ↦ hper_s s hs
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hmono
    linarith [hI_sub, hmono]
  have hI_int : IntervalIntegrable I volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hI_prod _ hi_c T ⟨hT, le_rfl⟩).integral_prod_left
  have hV0_nn : 0 ≤ V 0 :=
    setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ by
      dsimp only [vDens, r2, sFun]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hVT_nn : 0 ≤ V T :=
    setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ by
      dsimp only [vDens, r2, sFun]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hE0_eq : E 0 = (1 / 2 : ℝ) * ∫ x in pwBox lo hi,
      (((∑ i, da i 0 x ^ 2) + (∑ i, db i 0 x ^ 2)) - F (a 0 x ^ 2 + b 0 x ^ 2)) := by
    dsimp only [E, eDens, gSq, sFun]; rw [integral_const_mul]
  exact glassey_parabola_blowup_from_integral (hE0_eq ▸ hE0_neg) hV0_nn
    (by simpa only [← hE0_eq] using hT_gt) ⟨rfl, rfl⟩ hV_eq hI_int hI_le hVT_nn

end CompleteNLSBlowUp

end OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyBoxTheorem
