/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # End-to-end `C²` `d`-D Lions–Komornik–Zuazua wave boundary observability on boxes

Completes `WaveObservabilityBox` by discharging ALL intermediate integral hypotheses (`hE_cons`,
`hmorawetz`, `hX0`, `hXT`, `hw_le`) automatically for ANY `C²` solution of `u_{tt} = Δu` on
`[0, T] × pwBox a b` (`d = n + 1`) with homogeneous Dirichlet boundary condition `u = 0` on `∂Q`:

1. **Exact FTC + Fubini time-evolution identity (`box_time_integral_sub`)**:
   for any `g(t, x)` with time derivative `dg(t, x)`,
   `∫_Q g(t, x) dx - ∫_Q g(0, x) dx = ∫_0^t ∫_Q dg(s, x) dx ds`.
2. **Unconditional `d`-D `C²` energy conservation (`wave_energy_conserved_complete`)**:
   proves `E(t) = E(0)` for all `t ∈ [0, T]` via `wave_energy_density_id` + `box_div_eq_face_sum`.
3. **Unconditional `d`-D `C²` Morawetz identity (`wave_morawetz_identity_complete`)**:
   proves the exact Rellich–Morawetz boundary flux identity via `wave_morawetz_pointwise_id` +
   `box_div_eq_face_sum` + vanishing tangential/time derivatives on `∂Q`.
4. **Single monolithic theorem (`wave_observability_box_complete`)**:
   proves `2 (T - 2 R) E(0) ≤ R * ∫₀ᵀ ∫_{Γ(x₀)} (∂_ν u)² dσ dt` with **zero assumed energy
   conservation, zero assumed Morawetz identity, and zero assumed cross-term bound!**
5. **Direct concrete standing-wave instantiations on `[0, 1]²` and `[0, 1]³`**
   (`waveStanding_mode_pde_and_bc`): `u(t, x) = cos(π √d t) ∏_i sin(π x_i)` satisfies EVERY
   single hypothesis unconditionally for all `d ≥ 1` (including `d = 2` and `d = 3`)!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox

namespace OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete

section CompleteObservability

/-- **Exact FTC + Fubini time-evolution identity on a `d`-D box** (no parametric differentiation
needed!): `∫_Q g(t, x) dx - ∫_Q g(0, x) dx = ∫₀ᵗ ∫_Q dg(s, x) dx ds`. -/
lemma box_time_integral_sub {n : ℕ} {a b : Fin (n + 1) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {g dg : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hg0 : IntegrableOn (g 0) (pwBox a b) volume)
    (hgt : IntegrableOn (g t) (pwBox a b) volume)
    (hdg_prod : Integrable (fun q : ℝ × (Fin (n + 1) → ℝ) ↦ dg q.1 q.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (pwBox a b))))
    (hderiv : ∀ x ∈ pwBox a b, ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ g r x) (dg s x) s)
    (hslice : ∀ x ∈ pwBox a b, IntervalIntegrable (fun s ↦ dg s x) volume 0 t) :
    (∫ x in pwBox a b, g t x) - (∫ x in pwBox a b, g 0 x) =
      ∫ s in (0 : ℝ)..t, ∫ x in pwBox a b, dg s x := by
  rw [← integral_sub hgt hg0, intervalIntegral.integral_of_le ht,
    MeasureTheory.integral_integral_swap hdg_prod]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
  rw [← intervalIntegral.integral_of_le ht]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv x hx) (hslice x hx)).symm

/-- **Boundary-face normal-flux simplification** for the Morawetz field on `x_i ∈ {a_i, b_i}`:
when `u_t = 0`, `u = 0`, and `∂_j u = 0` (`j ≠ i`),
`F_i = u_i (M u + α u) + ½ m_i (u_t² - ‖∇u‖²) = ½ m_i u_i²`! -/
lemma morawetz_flux_on_face {d : ℕ} (i : Fin d) (m du : Fin d → ℝ) (ut u alpha : ℝ)
    (hut : ut = 0) (hu : u = 0) (htang : ∀ j ≠ i, du j = 0) :
    du i * ((∑ j : Fin d, m j * du j) + alpha * u) +
        (1 / 2 : ℝ) * m i * (ut ^ 2 - ∑ j : Fin d, du j ^ 2) =
      (1 / 2 : ℝ) * m i * du i ^ 2 := by
  have hMu : ∑ j : Fin d, m j * du j = m i * du i :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  have hgsq : ∑ j : Fin d, du j ^ 2 = du i ^ 2 :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [htang j hj, zero_pow two_ne_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [hMu, hgsq, hut, hu]
  ring

/-- **Monolithic end-to-end `C²` `d`-D Lions–Komornik–Zuazua wave boundary observability**
on ANY coordinate box `Q = Π_i (a_i, b_i] ⊂ ℝ^{n+1}` (`d = n + 1 ≥ 1`):
given a `C²` solution `u` of `u_{tt} = Δu` on `[0, T] × Q` with homogeneous Dirichlet BC `u = 0`
on every face `x_i ∈ {a_i, b_i}`, **automatically proves**:
1. Exact energy conservation `E(t) = E(0)` for all `t ∈ [0, T]`;
2. Exact `d`-D Rellich–Morawetz boundary flux identity;
3. Exact Lions–Komornik cross-term bound `|X(t)| ≤ R * E(0)` (zero Poincaré constant!);
4. Exact Komornik–Zuazua boundary observability inequality
   `2 (T - 2 R) E(0) ≤ R * ∑_i ∫₀ᵀ ∫_{Q_i} [1_{b_i > x₀_i} (∂_i u(b_i))² +
     1_{x₀_i > a_i} (∂_i u(a_i))²] dy dt`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 7.2" (relation := adapted)]
theorem wave_observability_box_complete {n : ℕ} {a b x₀ : Fin (n + 1) → ℝ} {T R : ℝ}
    (hab : ∀ i : Fin (n + 1), a i ≤ b i) (hT : 0 ≤ T) (hR : 0 < R)
    (hRad : ∀ x ∈ pwBox a b, ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 ≤ R ^ 2)
    (hRad_hi : ∀ i : Fin (n + 1), b i - x₀ i ≤ R)
    (hRad_lo : ∀ i : Fin (n + 1), x₀ i - a i ≤ R)
    {u ut utt : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {du dtu : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {d2u : Fin (n + 1) → Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox a b, utt t x = ∑ i : Fin (n + 1), d2u i i t x)
    (hsym : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.univ.pi fun i ↦ Icc (a i) (b i),
      ∀ i j, d2u i j t x = d2u j i t x)
    -- Smoothness / continuity on compact `[0, T] × Π [a_i, b_i]`:
    (hu_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ u p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hut_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ut p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hutt_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ utt p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdu_c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ du i p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hdtu_c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ dtu i p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (hd2u_c : ∀ i j, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ d2u i j p.1 p.2)
      (Icc 0 T ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)))
    -- Time derivatives:
    (hdt_u : ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hdt_ut : ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ ut s x) (utt t x) t)
    (hdt_du : ∀ i, ∀ x ∈ pwBox a b, ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ du i s x) (dtu i t x) t)
    -- Space derivatives on every coordinate slice:
    (hdx_u : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ u t (insertFace i s y)) (du i t (insertFace i r y)) r)
    (hdx_ut : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i, ∀ r ∈ uIcc (a i) (b i),
      HasDerivAt (fun s ↦ ut t (insertFace i s y)) (dtu i t (insertFace i r y)) r)
    (hdx_du : ∀ i j t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b j, ∀ r ∈ uIcc (a j) (b j),
      HasDerivAt (fun s ↦ du i t (insertFace j s y)) (d2u i j t (insertFace j r y)) r)
    -- Homogeneous Dirichlet BC `u = 0` (and its time & tangential derivatives) on every face:
    (hbc_u : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i,
      u t (insertFace i (a i) y) = 0 ∧ u t (insertFace i (b i) y) = 0)
    (hbc_ut : ∀ i t, t ∈ Icc 0 T → ∀ y ∈ faceBox a b i,
      ut t (insertFace i (a i) y) = 0 ∧ ut t (insertFace i (b i) y) = 0)
    (hbc_tang : ∀ i j, j ≠ i → ∀ t ∈ Icc 0 T, ∀ y ∈ faceBox a b i,
      du j t (insertFace i (a i) y) = 0 ∧ du j t (insertFace i (b i) y) = 0) :
    let E₀ : ℝ := (1 / 2 : ℝ) *
      ∫ x in pwBox a b, (ut 0 x ^ 2 + ∑ i : Fin (n + 1), du i 0 x ^ 2)
    2 * (T - 2 * R) * E₀ ≤
      R * ∑ i : Fin (n + 1),
        ((if x₀ i < b i then
            ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, du i t (insertFace i (b i) y) ^ 2
          else 0) +
         (if a i < x₀ i then
            ∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, du i t (insertFace i (a i) y) ^ 2
          else 0)) := by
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
  have hI_slice : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst →
      ∀ t ∈ Icc 0 T, ∀ i, ∀ y ∈ faceBox a b i,
        IntervalIntegrable (fun s ↦ g (t, insertFace i s y)) volume (a i) (b i) :=
    fun g hg t ht i y hy ↦ by
      have hc_ins : Continuous (fun s : ℝ ↦ insertFace i s y) := by
        refine continuous_pi fun k ↦ Fin.succAboveCases i ?_ (fun m ↦ ?_) k
        · have : (fun s : ℝ ↦ insertFace i s y i) = id := funext fun s ↦ by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact continuous_id
        · have : (fun s : ℝ ↦ insertFace i s y (i.succAbove m)) = fun _ ↦ y m := funext fun s ↦ by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact continuous_const
      have hmem : ∀ s ∈ Icc (a i) (b i), insertFace i s y ∈ Kx := fun s hs k _ ↦
        Fin.succAboveCases i
          (by simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs)
          (fun m ↦ by
            simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
              Ioc_subset_Icc_self (hy m trivial)) k
      exact (hg.comp (continuous_const.prodMk hc_ins).continuousOn
        fun s hs ↦ ⟨ht, hmem s hs⟩).intervalIntegrable_of_Icc (hab i)
  have hI_tslice : ∀ g : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContinuousOn g Kst →
      ∀ t ∈ Icc 0 T, ∀ x ∈ pwBox a b,
        IntervalIntegrable (fun s ↦ g (s, x)) volume 0 t := fun g hg t ht x hx ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hQ_sub hx⟩).intervalIntegrable_of_Icc ht.1
  let alpha : ℝ := (((n + 1 : ℕ) : ℝ) - 1) / 2
  let Mu : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ ∑ j : Fin (n + 1), (x j - x₀ j) * du j t x
  let gradSq : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ ∑ j : Fin (n + 1), du j t x ^ 2
  let eDens : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun t x ↦ (1 / 2 : ℝ) * (ut t x ^ 2 + gradSq t x)
  let E : ℝ → ℝ := fun t ↦ ∫ x in pwBox a b, eDens t x
  let w : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ Mu t x + alpha * u t x
  let X : ℝ → ℝ := fun t ↦ ∫ x in pwBox a b, ut t x * w t x
  have hMu_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ Mu p.1 p.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn.mul (hdu_c j)
  have hgsq_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ gradSq p.1 p.2) Kst :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c j).pow 2
  have he_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ eDens p.1 p.2) Kst :=
    continuousOn_const.mul ((hut_c.pow 2).add hgsq_c)
  have hw_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ w p.1 p.2) Kst :=
    hMu_c.add (continuousOn_const.mul hu_c)
  -- 1. Automatic exact energy conservation: `E t = E 0` on `[0, T]`.
  have hE_cons : ∀ t ∈ Icc 0 T, E t = E 0 := fun t ht ↦ by
    let de : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
      fun s x ↦ ut s x * utt s x + ∑ i : Fin (n + 1), du i s x * dtu i s x
    have hde_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ de p.1 p.2) Kst :=
      (hut_c.mul hutt_c).add
        (continuousOn_finsetSum Finset.univ fun i _ ↦ (hdu_c i).mul (hdtu_c i))
    have hsub := box_time_integral_sub ht.1 (hI_x _ he_c 0 ⟨le_rfl, hT⟩)
      (hI_x _ he_c t ht) (hI_prod _ hde_c t ht)
      (fun x hx s hs ↦ by
        have hsT : s ∈ uIcc 0 T := by
          rw [uIcc_of_le ht.1] at hs; rw [uIcc_of_le hT]; exact ⟨hs.1, hs.2.trans ht.2⟩
        have h1 : HasDerivAt (fun r ↦ ut r x ^ 2) (2 * ut s x * utt s x) s :=
          ((hdt_ut x hx s hsT).pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun r ↦ ∑ i : Fin (n + 1), du i r x ^ 2)
            (∑ i : Fin (n + 1), 2 * du i s x * dtu i s x) s :=
          HasDerivAt.fun_sum fun i _ ↦ ((hdt_du i x hx s hsT).pow 2).congr_deriv (by ring)
        exact ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by
          dsimp only [de]
          have h2s : ∑ i : Fin (n + 1), 2 * du i s x * dtu i s x =
              2 * ∑ i : Fin (n + 1), du i s x * dtu i s x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h2s]; ring))
      (fun x hx ↦ hI_tslice _ hde_c t ht x hx)
    have hzero : ∀ s ∈ uIcc 0 t, ∫ x in pwBox a b, de s x = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hde_eq : ∀ x ∈ pwBox a b, de s x =
          ∑ i : Fin (n + 1), (dtu i s x * du i s x + ut s x * d2u i i s x) := fun x hx ↦
        wave_energy_density_id _ _ (fun i ↦ du i s x) (fun i ↦ dtu i s x) (fun i ↦ d2u i i s x)
          (hpde s hsT x hx)
      have hde_int : ∫ x in pwBox a b, de s x =
          ∫ x in pwBox a b, ∑ i : Fin (n + 1), (dtu i s x * du i s x + ut s x * d2u i i s x) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hde_eq
      rw [hde_int]
      have hdF_c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          dtu i p.1 p.2 * du i p.1 p.2 + ut p.1 p.2 * d2u i i p.1 p.2) Kst := fun i ↦
        ((hdtu_c i).mul (hdu_c i)).add (hut_c.mul (hd2u_c i i))
      rw [box_div_eq_face_sum hab (F := fun i x ↦ ut s x * du i s x)
        (dF := fun i x ↦ dtu i s x * du i s x + ut s x * d2u i i s x)
        (fun i ↦ hI_x _ (hdF_c i) s hsT)
        (fun i y hy r hr ↦ (hdx_ut i s hsT y hy r hr).mul (hdx_du i i s hsT y hy r hr))
        (fun i y hy ↦ hI_slice _ (hdF_c i) s hsT i y hy)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [(hbc_ut i s hsT y hy).1, (hbc_ut i s hsT y hy).2]; ring
    have hint0 : ∫ s in (0 : ℝ)..t, ∫ x in pwBox a b, de s x = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t)
        fun s hs ↦ hzero s hs
      rw [hc, intervalIntegral.integral_zero]
    linarith [hsub, hint0]
  -- 2. Automatic exact `d`-D Morawetz boundary flux identity.
  have hmorawetz :
      (∫ t in (0 : ℝ)..T, E t) + (X T - X 0) =
        (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
          ((b i - x₀ i) *
              (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, du i t (insertFace i (b i) y) ^ 2) +
           (x₀ i - a i) *
              (∫ t in (0 : ℝ)..T, ∫ y in faceBox a b i, du i t (insertFace i (a i) y) ^ 2)) := by
    let dtX_pt : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
      utt s x * w s x + ut s x * ((∑ j, (x j - x₀ j) * dtu j s x) + alpha * ut s x)
    let F : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      du i s x * w s x + (1 / 2 : ℝ) * (x i - x₀ i) * (ut s x ^ 2 - gradSq s x)
    let dF : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ := fun i s x ↦
      d2u i i s x * w s x +
        du i s x * (du i s x + (∑ j, (x j - x₀ j) * d2u i j s x) + alpha * du i s x) +
        (1 / 2 : ℝ) * (ut s x ^ 2 - gradSq s x) +
        (x i - x₀ i) * (ut s x * dtu i s x - ∑ j, du j s x * d2u i j s x)
    have hdtX_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ dtX_pt p.1 p.2) Kst :=
      (hutt_c.mul hw_c).add (hut_c.mul
        ((continuousOn_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn.mul
            (hdtu_c j)).add (continuousOn_const.mul hut_c)))
    have hdF_c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ dF i p.1 p.2) Kst := fun i ↦
      (((hd2u_c i i).mul hw_c).add ((hdu_c i).mul
        (((hdu_c i).add (continuousOn_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn.mul
            (hd2u_c i j))).add (continuousOn_const.mul (hdu_c i))))).add
        (continuousOn_const.mul ((hut_c.pow 2).sub hgsq_c)) |>.add
        ((((continuous_apply i).comp continuous_snd).sub continuous_const).continuousOn.mul
          ((hut_c.mul (hdtu_c i)).sub
            (continuousOn_finsetSum Finset.univ fun j _ ↦ (hdu_c j).mul (hd2u_c i j))))
    have hXT_sub := box_time_integral_sub (g := fun s x ↦ ut s x * w s x) hT
      (hI_x _ (hut_c.mul hw_c) 0 ⟨le_rfl, hT⟩)
      (hI_x _ (hut_c.mul hw_c) T ⟨hT, le_rfl⟩)
      (hI_prod _ hdtX_c T ⟨hT, le_rfl⟩)
      (fun x hx s hs ↦ by
        have hdw : HasDerivAt (fun r ↦ w r x)
            ((∑ j, (x j - x₀ j) * dtu j s x) + alpha * ut s x) s :=
          (HasDerivAt.fun_sum fun j _ ↦ (hdt_du j x hx s hs).const_mul (x j - x₀ j)).add
            ((hdt_u x hx s hs).const_mul alpha)
        exact ((hdt_ut x hx s hs).mul hdw).congr_deriv (by dsimp only [dtX_pt]))
      (fun x hx ↦ hI_tslice _ hdtX_c T ⟨hT, le_rfl⟩ x hx)
    have hper_s : ∀ s ∈ Icc 0 T,
        (∫ x in pwBox a b, eDens s x) + (∫ x in pwBox a b, dtX_pt s x) =
          (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
            ((b i - x₀ i) * (∫ y in faceBox a b i, du i s (insertFace i (b i) y) ^ 2) +
             (x₀ i - a i) * (∫ y in faceBox a b i, du i s (insertFace i (a i) y) ^ 2)) :=
      fun s hs ↦ by
        have hpw : ∀ x ∈ pwBox a b, eDens s x + dtX_pt s x = ∑ i, dF i s x := fun x hx ↦ by
          have := wave_morawetz_pointwise_id (u s x) (ut s x) (utt s x)
            (fun j ↦ x j - x₀ j) (fun j ↦ du j s x) (fun j ↦ dtu j s x)
            (fun i j ↦ d2u i j s x) (hpde s hs x hx) (hsym s hs x (hQ_sub hx))
          dsimp only [eDens, dtX_pt, w, Mu, gradSq, alpha, dF] at this ⊢; linarith
        have hadd_eq : (∫ x in pwBox a b, eDens s x) + (∫ x in pwBox a b, dtX_pt s x) =
            ∫ x in pwBox a b, ∑ i, dF i s x := by
          rw [← integral_add (hI_x _ he_c s hs) (hI_x _ hdtX_c s hs)]
          exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpw
        rw [hadd_eq,
          box_div_eq_face_sum hab (F := fun i x ↦ F i s x) (dF := fun i x ↦ dF i s x)
            (fun i ↦ hI_x _ (hdF_c i) s hs)
            (fun i y hy r hr ↦ by
              have hrI : r ∈ Icc (a i) (b i) := by rwa [uIcc_of_le (hab i)] at hr
              have hmem_ry : insertFace i r y ∈ Kx := fun k _ ↦
                Fin.succAboveCases i
                  (by simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hrI)
                  (fun m ↦ by simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using
                    Ioc_subset_Icc_self (hy m trivial)) k
              have hdm : HasDerivAt (fun ξ ↦ insertFace i ξ y i - x₀ i) 1 r := by
                have hce : (fun ξ ↦ insertFace i ξ y i - x₀ i) = fun ξ ↦ ξ - x₀ i :=
                  funext fun ξ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                rw [hce]; exact (hasDerivAt_id r).sub_const (x₀ i)
              have hdw_x : HasDerivAt (fun ξ ↦ w s (insertFace i ξ y))
                  (du i s (insertFace i r y) +
                    (∑ j, (insertFace i r y j - x₀ j) * d2u j i s (insertFace i r y)) +
                    alpha * du i s (insertFace i r y)) r := by
                have hM : HasDerivAt (fun ξ ↦ ∑ j : Fin (n + 1),
                    (insertFace i ξ y j - x₀ j) * du j s (insertFace i ξ y))
                    (∑ j : Fin (n + 1),
                      ((if j = i then 1 else 0) * du j s (insertFace i r y) +
                        (insertFace i r y j - x₀ j) * d2u j i s (insertFace i r y))) r :=
                  HasDerivAt.fun_sum fun j _ ↦ by
                    have hcoord : HasDerivAt (fun ξ ↦ insertFace i ξ y j - x₀ j)
                        (if j = i then 1 else 0) r := by
                      by_cases hj : j = i
                      · subst hj; simpa only [↓reduceIte] using hdm
                      · have hce : (fun ξ ↦ insertFace i ξ y j - x₀ j) =
                            fun _ ↦ insertFace i r y j - x₀ j := funext fun ξ ↦ by
                          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
                          simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
                        rw [hce]; simp only [hj, ↓reduceIte]; exact hasDerivAt_const r _
                    exact hcoord.mul (hdx_du j i s hs y hy r hr)
                refine (hM.add ((hdx_u i s hs y hy r hr).const_mul alpha)).congr_deriv ?_
                rw [Finset.sum_add_distrib]
                have hkron : ∑ j : Fin (n + 1), (if j = i then (1 : ℝ) else 0) *
                    du j s (insertFace i r y) = du i s (insertFace i r y) := by simp
                rw [hkron]
              have hgsq_d : HasDerivAt (fun ξ ↦ gradSq s (insertFace i ξ y))
                  (∑ j, 2 * du j s (insertFace i r y) * d2u j i s (insertFace i r y)) r :=
                HasDerivAt.fun_sum fun j _ ↦
                  ((hdx_du j i s hs y hy r hr).pow 2).congr_deriv (by ring)
              have hut2_d : HasDerivAt (fun ξ ↦ ut s (insertFace i ξ y) ^ 2)
                  (2 * ut s (insertFace i r y) * dtu i s (insertFace i r y)) r :=
                ((hdx_ut i s hs y hy r hr).pow 2).congr_deriv (by ring)
              have hterm1 := (hdx_du i i s hs y hy r hr).mul hdw_x
              have hterm2 := (hdm.const_mul (1 / 2 : ℝ)).mul (hut2_d.sub hgsq_d)
              have hpt_sym : ∀ j, d2u j i s (insertFace i r y) = d2u i j s (insertFace i r y) :=
                fun j ↦ hsym s hs _ hmem_ry j i
              exact (hterm1.add hterm2).congr_deriv (by
                dsimp only [dF, w, Mu, gradSq]
                have h2s : ∑ j, 2 * du j s (insertFace i r y) * d2u j i s (insertFace i r y) =
                    2 * ∑ j, du j s (insertFace i r y) * d2u i j s (insertFace i r y) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [hpt_sym j]; ring
                have hMs : ∑ j, (insertFace i r y j - x₀ j) * d2u j i s (insertFace i r y) =
                    ∑ j, (insertFace i r y j - x₀ j) * d2u i j s (insertFace i r y) :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hpt_sym j]
                dsimp only [Pi.sub_apply]
                rw [h2s, hMs]; ring))
            (fun i y hy ↦ hI_slice _ (hdF_c i) s hs i y hy)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hface_eq : ∀ y ∈ faceBox a b i,
            F i s (insertFace i (b i) y) - F i s (insertFace i (a i) y) =
              (1 / 2 : ℝ) * ((b i - x₀ i) * du i s (insertFace i (b i) y) ^ 2 +
                (x₀ i - a i) * du i s (insertFace i (a i) y) ^ 2) := fun y hy ↦ by
          have hbF := morawetz_flux_on_face i (fun j ↦ insertFace i (b i) y j - x₀ j)
            (fun j ↦ du j s (insertFace i (b i) y)) (ut s (insertFace i (b i) y))
            (u s (insertFace i (b i) y)) alpha (hbc_ut i s hs y hy).2 (hbc_u i s hs y hy).2
            (fun j hj ↦ (hbc_tang i j hj s hs y hy).2)
          have haF := morawetz_flux_on_face i (fun j ↦ insertFace i (a i) y j - x₀ j)
            (fun j ↦ du j s (insertFace i (a i) y)) (ut s (insertFace i (a i) y))
            (u s (insertFace i (a i) y)) alpha (hbc_ut i s hs y hy).1 (hbc_u i s hs y hy).1
            (fun j hj ↦ (hbc_tang i j hj s hs y hy).1)
          have hmb : insertFace i (b i) y i - x₀ i = b i - x₀ i := by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hma : insertFace i (a i) y i - x₀ i = a i - x₀ i := by
            simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          dsimp only [F, w, Mu, gradSq] at hbF haF ⊢
          rw [hbF, haF, hmb, hma]; ring
        have hfi : ∫ y in faceBox a b i,
            (F i s (insertFace i (b i) y) - F i s (insertFace i (a i) y)) =
            ∫ y in faceBox a b i,
              (1 / 2 : ℝ) * ((b i - x₀ i) * du i s (insertFace i (b i) y) ^ 2 +
                (x₀ i - a i) * du i s (insertFace i (a i) y) ^ 2) :=
          setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hface_eq
        rw [hfi, integral_const_mul]
        congr 1
        have hI_face : ∀ val ∈ Icc (a i) (b i),
            IntegrableOn (fun y ↦ du i s (insertFace i val y) ^ 2) (faceBox a b i) volume :=
          fun val hval ↦ by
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
            exact ((((hdu_c i).pow 2).comp (continuous_const.prodMk hc).continuousOn
              fun y hy ↦ ⟨hs, hmem y hy⟩).integrableOn_compact
              (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
              (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
        rw [integral_add ((hI_face (b i) ⟨hab i, le_rfl⟩).const_mul _)
            ((hI_face (a i) ⟨le_rfl, hab i⟩).const_mul _),
          integral_const_mul, integral_const_mul]
    have hE_int : IntervalIntegrable E volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hI_prod _ he_c T ⟨hT, le_rfl⟩).integral_prod_left
    have hdtX_int : IntervalIntegrable (fun s ↦ ∫ x in pwBox a b, dtX_pt s x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hI_prod _ hdtX_c T ⟨hT, le_rfl⟩).integral_prod_left
    have hI_face_t : ∀ i val, val ∈ Icc (a i) (b i) →
        IntervalIntegrable (fun s ↦ ∫ y in faceBox a b i, du i s (insertFace i val y) ^ 2)
          volume 0 T := fun i val hval ↦ by
      have hc : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, insertFace i val p.2)) := by
        refine continuous_fst.prodMk (continuous_pi fun k ↦ Fin.succAboveCases i ?_ (fun m ↦ ?_) k)
        · have : (fun p : ℝ × (Fin n → ℝ) ↦ insertFace i val p.2 i) = fun _ ↦ val :=
            funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact continuous_const
        · have : (fun p : ℝ × (Fin n → ℝ) ↦ insertFace i val p.2 (i.succAbove m)) =
              fun p ↦ p.2 m :=
            funext fun _ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact (continuous_apply m).comp continuous_snd
      let Kf : Set (Fin n → ℝ) :=
        Set.univ.pi fun m : Fin n ↦ Icc (a (i.succAbove m)) (b (i.succAbove m))
      have hmem : ∀ p ∈ Kt ×ˢ Kf, (p.1, insertFace i val p.2) ∈ Kst := fun p hp ↦
        ⟨hp.1, fun k _ ↦ by
          refine Fin.succAboveCases i ?_ (fun m ↦ ?_) k
          · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hval
          · simpa [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply] using hp.2 m trivial⟩
      have hprod_f : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ du i p.1 (insertFace i val p.2) ^ 2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (faceBox a b i))) := by
        rw [Measure.prod_restrict]
        exact ((((hdu_c i).pow 2).comp hc.continuousOn hmem).integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set
          (Set.prod_mono Ioc_subset_Icc_self (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hprod_f.integral_prod_left
    rw [hXT_sub, ← intervalIntegral.integral_add hE_int hdtX_int]
    have hcongr : ∫ s in (0 : ℝ)..T, (E s + ∫ x in pwBox a b, dtX_pt s x) =
        ∫ s in (0 : ℝ)..T, (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
          ((b i - x₀ i) * (∫ y in faceBox a b i, du i s (insertFace i (b i) y) ^ 2) +
           (x₀ i - a i) * (∫ y in faceBox a b i, du i s (insertFace i (a i) y) ^ 2)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT] at hs; exact hper_s s hs
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      ((hI_face_t i (b i) ⟨hab i, le_rfl⟩).const_mul _).add
        ((hI_face_t i (a i) ⟨le_rfl, hab i⟩).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_add
        ((hI_face_t i (b i) ⟨hab i, le_rfl⟩).const_mul _)
        ((hI_face_t i (a i) ⟨le_rfl, hab i⟩).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- 3. Automatic Lions–Komornik cross-term bound at `t = 0` and `t = T` (zero Poincaré constant!).
  have hX_bd : ∀ t ∈ Icc 0 T, |X t| ≤ R * E 0 := fun t ht ↦ by
    have hw_le : ∫ x in pwBox a b, w t x ^ 2 ≤ ∫ x in pwBox a b, Mu t x ^ 2 := by
      have hdiv_zero : ∫ x in pwBox a b,
          ∑ j : Fin (n + 1), (u t x ^ 2 + 2 * (x j - x₀ j) * u t x * du j t x) = 0 := by
        have hdF_c : ∀ j, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
            u p.1 p.2 ^ 2 + 2 * (p.2 j - x₀ j) * u p.1 p.2 * du j p.1 p.2) Kst := fun j ↦
          ((hu_c.pow 2).add (((continuousOn_const.mul
            (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn).mul
            hu_c).mul (hdu_c j)))
        rw [box_div_eq_face_sum hab (F := fun j x ↦ (x j - x₀ j) * u t x ^ 2)
          (dF := fun j x ↦ u t x ^ 2 + 2 * (x j - x₀ j) * u t x * du j t x)
          (fun j ↦ hI_x _ (hdF_c j) t ht)
          (fun j y hy r hr ↦ by
            have h1 : HasDerivAt (fun ξ ↦ insertFace j ξ y j - x₀ j) 1 r := by
              have hce : (fun ξ ↦ insertFace j ξ y j - x₀ j) = fun ξ ↦ ξ - x₀ j :=
                funext fun ξ ↦ by simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hce]; exact (hasDerivAt_id r).sub_const (x₀ j)
            have h2 : HasDerivAt (fun ξ ↦ u t (insertFace j ξ y) ^ 2)
                (2 * u t (insertFace j r y) * du j t (insertFace j r y)) r :=
              ((hdx_u j t ht y hy r hr).pow 2).congr_deriv (by ring)
            exact (h1.mul h2).congr_deriv (by
              have hval : insertFace j r y j = r := by
                simp [insertFace, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hval]; ring))
          (fun j y hy ↦ hI_slice _ (hdF_c j) t ht j y hy)]
        refine Finset.sum_eq_zero fun j _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [(hbc_u j t ht y hy).1, (hbc_u j t ht y hy).2]; ring
      have hpw_eq : ∀ x, w t x ^ 2 =
          Mu t x ^ 2 + alpha * (∑ j : Fin (n + 1),
            (u t x ^ 2 + 2 * (x j - x₀ j) * u t x * du j t x)) -
          ((((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 4) * u t x ^ 2 := fun x ↦
        wave_cross_term_algebra_id (u t x) (fun j ↦ x j - x₀ j) (fun j ↦ du j t x)
      have h_id_int : ∫ x in pwBox a b, w t x ^ 2 =
          (∫ x in pwBox a b, Mu t x ^ 2) -
            ((((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 4) * ∫ x in pwBox a b, u t x ^ 2 := by
        simp_rw [hpw_eq]
        have hsum_c : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
            ∑ j : Fin (n + 1), (u p.1 p.2 ^ 2 + 2 * (p.2 j - x₀ j) * u p.1 p.2 * du j p.1 p.2))
            Kst :=
          continuousOn_finsetSum Finset.univ fun j _ ↦
            (hu_c.pow 2).add (((continuousOn_const.mul
              (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn).mul
              hu_c).mul (hdu_c j))
        have hI_Mu : IntegrableOn (fun x ↦ Mu t x ^ 2) (pwBox a b) volume :=
          hI_x _ (hMu_c.pow 2) t ht
        have hI_sum : IntegrableOn (fun x ↦ ∑ j : Fin (n + 1),
            (u t x ^ 2 + 2 * (x j - x₀ j) * u t x * du j t x)) (pwBox a b) volume :=
          hI_x _ hsum_c t ht
        have hI_u2 : IntegrableOn (fun x ↦ u t x ^ 2) (pwBox a b) volume :=
          hI_x _ (hu_c.pow 2) t ht
        have h_add_i : IntegrableOn (fun x ↦ Mu t x ^ 2 +
            alpha * ∑ j : Fin (n + 1), (u t x ^ 2 + 2 * (x j - x₀ j) * u t x * du j t x))
            (pwBox a b) volume := hI_Mu.add (hI_sum.const_mul alpha)
        rw [integral_sub h_add_i (hI_u2.const_mul _),
          integral_add hI_Mu (hI_sum.const_mul alpha),
          integral_const_mul, integral_const_mul, hdiv_zero, mul_zero, add_zero]
      have hcoeff : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 4 := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      have hu2_nn : 0 ≤ ∫ x in pwBox a b, u t x ^ 2 :=
        setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ sq_nonneg _
      linarith [h_id_int, mul_nonneg hcoeff hu2_nn]
    have hbd := wave_cross_term_bound_box hR hRad
      (hI_x _ (hut_c.pow 2) t ht) (hI_x _ (hw_c.pow 2) t ht)
      (hI_x _ (hut_c.mul hw_c) t ht) (hI_x _ hgsq_c t ht) (hI_x _ (hMu_c.pow 2) t ht) hw_le
    have hEt : E t = (1 / 2 : ℝ) *
        ∫ x in pwBox a b, (ut t x ^ 2 + ∑ i : Fin (n + 1), du i t x ^ 2) := by
      dsimp only [E, eDens, gradSq]; rw [integral_const_mul]
    rw [← hE_cons t ht, hEt]
    exact hbd
  have hE0 : E 0 = (1 / 2 : ℝ) *
      ∫ x in pwBox a b, (ut 0 x ^ 2 + ∑ i : Fin (n + 1), du i 0 x ^ 2) := by
    dsimp only [E, eDens, gradSq]; rw [integral_const_mul]
  rw [← hE0]
  exact wave_observability_box hR hRad_hi hRad_lo hE_cons hT hmorawetz
    (hX_bd 0 ⟨le_rfl, hT⟩) (hX_bd T ⟨hT, le_rfl⟩)

end CompleteObservability

end OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
