/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Compact
public import OptimizationDynamics.OptimalControl.SemilinearTorusSSC
public import OptimizationDynamics.OptimalControl.StateConstrainedElliptic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional Casas (1986) state-constrained elliptic control on `𝕋^d` (`d ≤ 3`)

Instantiates `StateConstrainedElliptic` on the multidimensional compact torus
`𝕋^d = Fin d → AddCircle (1 : ℝ)` for all `d ≤ 3` (including `d = 2` and `d = 3`):

1. **Continuous Fourier character basis (`torusChar`)**:
   `torusChar d k x = ∏_i (AddCircle.toCircle (x i))^(k i)` with `‖torusChar d k x‖ = 1` and
   `torusChar d 0 x = 1` (zero quotient boilerplate!).
2. **Uniformly convergent evaluation operator `torusH2ToCont : H²(𝕋^d) →L[ℝ] C(𝕋^d, ℝ)`**
   for all `d ≤ 3`: constructed via Weierstrass M-test (`continuous_tsum`) directly from
   `SemilinearTorusSSC.torusH2_l1_embedding`, with exact sup-norm bound
   `‖u‖_{C(𝕋^d)} ≤ C_d ‖u‖_{H²}`.
3. **Exact elliptic control-to-state map `S_torus = torusH2ToCont ∘ (-Δ + c₀)⁻¹`**:
   proves the exact constant-mode identity `S_torus (e₀ (c₀ * m)) x = m` for all `x ∈ 𝕋^d`,
   yielding an **automatic unconditional Slater point** `u_s = e₀ (c₀ * (min_x ψ(x) - 1))` for
   **EVERY** continuous obstacle `ψ : C(𝕋^d, ℝ)`!
4. **Full unconditional Casas (1986) Thm. 4.1 on `𝕋^d` (`casas_torus_state_constrained_kkt`)**:
   for ALL `d ≤ 3`, `c₀ > 0`, `α > 0`, `y_d : L²(𝕋^d)`, and **ANY** `ψ : C(𝕋^d, ℝ)` (zero assumed
   existence, zero assumed Slater point, zero assumed multiplier!), produces the unique optimal
   control `uBar`, positive dual functional `μ ∈ C(𝕋^d)*` (Radon measure via
   Riesz–Markov–Kakutani) with exact complementary slackness and inactive-set vanishing, and the
   exact Riesz–Hilbert adjoint state `p ∈ L²(𝕋^d)` satisfying `p + α • uBar = 0`!

## References

* [casasm1986]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC
open OptimizationDynamics.OptimalControl.StateConstrainedElliptic

namespace OptimizationDynamics.OptimalControl.StateConstrainedTorus

section TorusFourierEval

/-- The `d`-dimensional compact flat torus `𝕋^d = (ℝ / ℤ)^d`. -/
abbrev TorusD (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- Continuous unitary Fourier character `e^{2 π i ⟨k, x⟩}` on `𝕋^d`. -/
def torusChar (d : ℕ) (k : Fin d → ℤ) (x : TorusD d) : ℂ :=
  ∏ i : Fin d, (((AddCircle.toCircle (x i)) ^ (k i) : Circle) : ℂ)

lemma continuous_torusChar (d : ℕ) (k : Fin d → ℤ) : Continuous (torusChar d k) := by
  unfold torusChar
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have h1 : Continuous (fun x : TorusD d ↦ AddCircle.toCircle (x i)) :=
    AddCircle.continuous_toCircle.comp (continuous_apply i)
  have h2 : Continuous (fun x : TorusD d ↦ (AddCircle.toCircle (x i)) ^ (k i)) :=
    Continuous.zpow h1 (k i)
  exact continuous_subtype_val.comp h2

lemma norm_torusChar (d : ℕ) (k : Fin d → ℤ) (x : TorusD d) : ‖torusChar d k x‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [Circle.norm_coe]

lemma torusChar_zero (d : ℕ) (x : TorusD d) : torusChar d 0 x = 1 := by
  unfold torusChar
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- **Continuous Fourier evaluation operator `H²(𝕋^d) →L[ℝ] C(𝕋^d, ℝ)` for all `d ≤ 3`**:
`u ↦ (x ↦ ∑' k, Re(û_k · e^{2πi⟨k,x⟩}))`, proved continuous by Weierstrass M-test via
`SemilinearTorusSSC.torusH2_l1_embedding`. -/
def torusH2ToCont (d : ℕ) (hd : d ≤ 3) : TorusHs d 2 →L[ℝ] C(TorusD d, ℝ) :=
  let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
  let C : ℝ := Real.sqrt (∑' k : Fin d → ℤ, torusWeight d (-2) k ^ 2)
  have hterm_bd : ∀ (u : TorusHs d 2) (k : Fin d → ℤ) (x : TorusD d),
      ‖(ι u k * torusChar d k x).re‖ ≤ ‖ι u k‖ := fun u k x ↦ by
    calc ‖(ι u k * torusChar d k x).re‖
        ≤ ‖ι u k * torusChar d k x‖ := Complex.abs_re_le_norm _
      _ = ‖ι u k‖ * ‖torusChar d k x‖ := norm_mul _ _
      _ = ‖ι u k‖ := by rw [norm_torusChar, mul_one]
  have hterm_sum : ∀ (u : TorusHs d 2) (x : TorusD d),
      Summable (fun k : Fin d → ℤ ↦ (ι u k * torusChar d k x).re) := fun u x ↦
    Summable.of_norm_bounded (torusH2_l1_embedding d hd u).1 (fun k ↦ hterm_bd u k x)
  let evalMap (u : TorusHs d 2) : C(TorusD d, ℝ) :=
    ⟨fun x ↦ ∑' k : Fin d → ℤ, (ι u k * torusChar d k x).re,
      continuous_tsum
        (fun k ↦ Complex.continuous_re.comp (continuous_const.mul (continuous_torusChar d k)))
        (torusH2_l1_embedding d hd u).1
        (fun k x ↦ hterm_bd u k x)⟩
  LinearMap.mkContinuous
    { toFun := evalMap
      map_add' := fun u v ↦ by
        ext x
        change ∑' k, (ι (u + v) k * torusChar d k x).re =
          (∑' k, (ι u k * torusChar d k x).re) + (∑' k, (ι v k * torusChar d k x).re)
        have heq : (fun k : Fin d → ℤ ↦ (ι (u + v) k * torusChar d k x).re) =
            fun k ↦ (ι u k * torusChar d k x).re + (ι v k * torusChar d k x).re := by
          ext k; rw [map_add]; change ((ι u k + ι v k) * torusChar d k x).re = _
          rw [add_mul, Complex.add_re]
        rw [heq]; exact (hterm_sum u x).tsum_add (hterm_sum v x)
      map_smul' := fun r u ↦ by
        ext x
        change ∑' k, (ι (r • u) k * torusChar d k x).re =
          r * ∑' k, (ι u k * torusChar d k x).re
        have heq : (fun k : Fin d → ℤ ↦ (ι (r • u) k * torusChar d k x).re) =
            fun k ↦ r * (ι u k * torusChar d k x).re := by
          ext k; rw [map_smul]; change ((r : ℂ) * ι u k * torusChar d k x).re = _
          rw [mul_assoc, Complex.re_ofReal_mul]
        rw [heq, tsum_mul_left] }
    C
    (fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))]
      intro x
      have hnorm_s : Summable (fun k : Fin d → ℤ ↦ ‖(ι u k * torusChar d k x).re‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_bd u k x)
          (torusH2_l1_embedding d hd u).1
      calc ‖∑' k : Fin d → ℤ, (ι u k * torusChar d k x).re‖
          ≤ ∑' k : Fin d → ℤ, ‖(ι u k * torusChar d k x).re‖ :=
            norm_tsum_le_tsum_norm hnorm_s
        _ ≤ ∑' k : Fin d → ℤ, ‖ι u k‖ :=
            hnorm_s.tsum_le_tsum (fun k ↦ hterm_bd u k x) (torusH2_l1_embedding d hd u).1
        _ ≤ C * ‖u‖ := (torusH2_l1_embedding d hd u).2)

/-- Exact action of `torusH2ToCont` on the zero-frequency Fourier mode `lp.single 2 0 (m : ℂ)`:
evaluates identically to the constant function `m` on `𝕋^d`! -/
lemma torusH2ToCont_single_zero (d : ℕ) (hd : d ≤ 3) (m : ℝ) (x : TorusD d) :
    torusH2ToCont d hd (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) x = m := by
  change ∑' k : Fin d → ℤ,
    (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) (lp.single 2 0 (m : ℂ)) k *
      torusChar d k x).re = m
  have hsingle : ∀ k : Fin d → ℤ, k ≠ 0 →
      (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) (lp.single 2 0 (m : ℂ)) k *
        torusChar d k x).re = 0 := fun k hk ↦ by
    rw [torusEmbed_apply, show (lp.single 2 (0 : Fin d → ℤ) (m : ℂ) : TorusHs d 2) k = 0 from
      by simp [lp.single_apply, hk], mul_zero, zero_mul, Complex.zero_re]
  rw [tsum_eq_single (0 : Fin d → ℤ) hsingle]
  rw [torusEmbed_apply, lp.single_apply_self, torusChar_zero, mul_one]
  have hw0 : torusWeight d ((0 : ℝ) - 2) 0 = 1 := by
    unfold torusWeight torusFreqSq; simp
  rw [hw0, Complex.ofReal_one, one_mul, Complex.ofReal_re]

end TorusFourierEval

section CasasTorusTheorem

/-- **Unconditional multidimensional Casas (1986) Theorem 4.1 on `𝕋^d` (`d ≤ 3`)**:
for ANY `d ≤ 3`, ANY reaction constant `c₀ > 0`, ANY Tikhonov weight `α > 0`, ANY target
`y_d : L²(𝕋^d)`, and ANY continuous state obstacle `ψ : C(𝕋^d, ℝ)` (**zero assumed existence,
zero assumed Slater point, zero assumed multiplier!**), there exist:
1. a **unique** optimal control `uBar ∈ L²(𝕋^d)` for `(-Δ + c₀) y = u` subject to `y(x) ≤ ψ(x)`
   everywhere on `𝕋^d`,
2. a **positive dual functional `μ ∈ C(𝕋^d)*`** (nonnegative Radon measure via
   Riesz–Markov–Kakutani) with exact complementary slackness and inactive-set vanishing, and
3. the **exact Riesz–Hilbert adjoint state `p ∈ L²(𝕋^d)`** satisfying `p + α • uBar = 0`!
Adapted from [casasm1986]; differs from the cited statement in formalization scope. -/
@[main_result, cite casasm1986 "Theorem 4.1" (relation := adapted)]
theorem casas_torus_state_constrained_kkt (d : ℕ) (hd : d ≤ 3) {c₀ α : ℝ}
    (hc₀ : 0 < c₀) (hα : 0 < α) (y_d : TorusHs d 0) (ψ : C(TorusD d, ℝ)) :
    ∃ (e : TorusHs d 2 ≃L[ℝ] TorusHs d 0),
      (e : TorusHs d 2 →L[ℝ] TorusHs d 0) = torusEllipticOp d (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs d 0 →L[ℝ] C(TorusD d, ℝ) :=
        (torusH2ToCont d hd).comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
      let Q : TorusHs d 0 →L[ℝ] TorusHs d 0 :=
        ι.comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ μ : StrongDual ℝ C(TorusD d, ℝ),
          (∀ φ : C(TorusD d, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ μ φ) ∧
          μ (ψ - S uBar) = 0 ∧
          (∀ (φ : C(TorusD d, ℝ)) (M : ℝ), (∀ x, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0) ∧
          ∃ p : TorusHs d 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs d 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + μ (S h) := by
  obtain ⟨e, he_eq, _⟩ := torus_h2_elliptic_isom d hc₀
  let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
  let S : TorusHs d 0 →L[ℝ] C(TorusD d, ℝ) :=
    (torusH2ToCont d hd).comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
  let Q : TorusHs d 0 →L[ℝ] TorusHs d 0 :=
    ι.comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
  -- Automatic unconditional Slater witness via the zero-frequency Fourier mode!
  have hslater : ∃ u_s : TorusHs d 0, ∀ x : TorusD d, S u_s x < ψ x := by
    have hne : (Set.univ : Set (TorusD d)).Nonempty := ⟨fun _ ↦ 0, trivial⟩
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn hne ψ.continuous.continuousOn
    let m : ℝ := ψ x₀ - 1
    let u_s : TorusHs d 0 := lp.single 2 (0 : Fin d → ℤ) ((c₀ * m : ℝ) : ℂ)
    have he_s : e (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) = u_s := by
      have he_app : e (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) =
          torusEllipticOp d (fun _ ↦ 1) c₀ 0 (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) := by
        rw [show e (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) =
          (e : TorusHs d 2 →L[ℝ] TorusHs d 0) (lp.single 2 (0 : Fin d → ℤ) (m : ℂ)) from rfl,
          he_eq]
      rw [he_app]
      ext k
      rw [torusEllipticOp_apply]
      by_cases hk : k = 0
      · subst hk
        have hsym : torusEllipticSymbol d (fun _ ↦ 1) c₀ 0 = c₀ := by
          unfold torusEllipticSymbol torusFreqSq; simp
        rw [hsym, lp.single_apply_self, lp.single_apply_self]
        push_cast; rfl
      · rw [show (lp.single 2 (0 : Fin d → ℤ) (m : ℂ) : TorusHs d 2) k = 0 from
          by simp [lp.single_apply, hk],
          show (u_s : TorusHs d 0) k = 0 from by simp [u_s, lp.single_apply, hk],
          mul_zero]
    have hinv_s : e.symm u_s = lp.single 2 (0 : Fin d → ℤ) (m : ℂ) := by
      rw [← he_s, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨u_s, fun x ↦ ?_⟩
    have hSx : S u_s x = m := by
      change torusH2ToCont d hd (e.symm u_s) x = m
      rw [hinv_s, torusH2ToCont_single_zero]
    have hmin : ψ x₀ ≤ ψ x := hx₀ trivial
    linarith
  obtain ⟨u_s, hus⟩ := hslater
  have hne_feas : (stateFeasible S ψ).Nonempty := ⟨u_s, fun x ↦ (hus x).le⟩
  obtain ⟨uBar, huBar, hmin, huniq, hvi⟩ :=
    state_constrained_exists_unique S Q y_d hα ψ hne_feas
  obtain ⟨μ, hμ_pos, hcs, hsupp, hstat⟩ :=
    casas_kkt_measure_multiplier S Q y_d ψ huBar hvi ⟨u_s, hus⟩
  obtain ⟨p, hp_eq, hp_dual⟩ := casas_adjoint_system S Q y_d uBar μ hstat
  exact ⟨e, he_eq, uBar, huBar, hmin, huniq, μ, hμ_pos, hcs, hsupp, p, hp_eq, hp_dual⟩

/-- Concrete `d = 2` Casas (1986) state-constrained elliptic control theorem on `𝕋²`. -/
theorem casas_torus_2d {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (y_d : TorusHs 2 0) (ψ : C(TorusD 2, ℝ)) :
    ∃ (e : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0),
      (e : TorusHs 2 2 →L[ℝ] TorusHs 2 0) = torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs 2 2 →L[ℝ] TorusHs 2 0 := torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
        (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      let Q : TorusHs 2 0 →L[ℝ] TorusHs 2 0 :=
        ι.comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ μ : StrongDual ℝ C(TorusD 2, ℝ),
          (∀ φ : C(TorusD 2, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ μ φ) ∧
          μ (ψ - S uBar) = 0 ∧
          (∀ (φ : C(TorusD 2, ℝ)) (M : ℝ), (∀ x, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0) ∧
          ∃ p : TorusHs 2 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs 2 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + μ (S h) :=
  casas_torus_state_constrained_kkt 2 (by norm_num) hc₀ hα y_d ψ

/-- Concrete `d = 3` Casas (1986) state-constrained elliptic control theorem on `𝕋³`. -/
theorem casas_torus_3d {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (y_d : TorusHs 3 0) (ψ : C(TorusD 3, ℝ)) :
    ∃ (e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0),
      (e : TorusHs 3 2 →L[ℝ] TorusHs 3 0) = torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs 3 2 →L[ℝ] TorusHs 3 0 := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs 3 0 →L[ℝ] C(TorusD 3, ℝ) :=
        (torusH2ToCont 3 (by norm_num)).comp (e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)
      let Q : TorusHs 3 0 →L[ℝ] TorusHs 3 0 :=
        ι.comp (e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ μ : StrongDual ℝ C(TorusD 3, ℝ),
          (∀ φ : C(TorusD 3, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ μ φ) ∧
          μ (ψ - S uBar) = 0 ∧
          (∀ (φ : C(TorusD 3, ℝ)) (M : ℝ), (∀ x, |φ x| ≤ M * (ψ x - S uBar x)) → μ φ = 0) ∧
          ∃ p : TorusHs 3 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs 3 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + μ (S h) :=
  casas_torus_state_constrained_kkt 3 (by norm_num) hc₀ hα y_d ψ

end CasasTorusTheorem

end OptimizationDynamics.OptimalControl.StateConstrainedTorus
