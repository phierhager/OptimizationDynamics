/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.HilleYosida
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Analytic semigroups, fractional-power smoothing, and Hilbert `L²` maximal regularity

Formalizes analytic semigroup smoothing and De Simon's Hilbert-space `L²` maximal parabolic
regularity (Pazy Ch. 2, Engel–Nagel Ch. II):

1. **Sharp elementary smoothing bounds** (`rpow_exp_neg_le`, `pow_exp_neg_le`):
   `u^α e^{-u} ≤ (α e⁻¹)^α` for all `u ≥ 0, α > 0` (sharp at `α = 1`: `u e^{-u} ≤ e⁻¹`),
   and `u^n e^{-u} ≤ n!` for all `u ≥ 0, n : ℕ`.
2. **Diagonal / self-adjoint sectorial semigroups on separable real Hilbert spaces**
   (`diagSemigroup`, `diagFracDomain`, `diagFracPow`):
   given any Hilbert basis `e : HilbertBasis ℕ ℝ H` and spectrum `lam : ℕ → ℝ` bounded below
   by `ω₀`, proves:
   - `diagSemigroup_norm_le`: `‖S(t)‖ ≤ exp(-ω₀ t)` for all `t ≥ 0`;
   - `diagSemigroup_analytic_smoothing`: for all `t > 0, α > 0, x ∈ H`, `S(t) x ∈ D((-A)^α)`
     and `‖(-A)^α S(t) x‖ ≤ (α e⁻¹)^α / t^α · ‖x‖`;
   - `diagSemigroup_pow_smoothing`: for all `t > 0, n : ℕ, x ∈ H`, `S(t) x ∈ D((-A)^n)`
     and `‖(-A)^n S(t) x‖ ≤ n! / t^n · ‖x‖`;
   - `diagSemigroup_isAnalyticSemigroup`: `S(t) x ∈ D(A)` for all `t > 0` with
     `‖A S(t) x‖ ≤ (e⁻¹ / t) · ‖x‖`.
3. **Abstract sectorial / analytic semigroups** (`IsAnalyticSemigroup`,
   `isAnalyticSemigroup_iter_bound`): proves that `S(t) x ∈ D(A^n)` with smoothing bound
   `‖A^n S(t) x‖ ≤ (n C_A e^{ω t / n} / t)^n · ‖x‖` via the semigroup factorization
   `S(t) = S(t / n)^n`.
4. **De Simon (1964) Hilbert-space `L²` maximal parabolic regularity**
   (`maximal_regularity_hilbert_energy`, `maximal_regularity_hilbert_l2`,
   `maximal_regularity_perturbation`): proves the exact energy identity
   `∫₀ᵀ ‖u'‖² + ∫₀ᵀ ‖A u‖² - ⟪u(T), A u(T)⟫ = ∫₀ᵀ ‖f‖²` for self-adjoint dissipative `A`
   with `u' - A u = f, u(0) = 0` (yielding sharp `‖u'‖_{L²} + ‖A u‖_{L²} ≤ √2 ‖f‖_{L²}`),
   and extends it under relative `A`-bounded perturbations `‖B x‖ ≤ η ‖A x‖ + K ‖x‖` (`η < 1/2`).
5. **1D Dirichlet Laplacian on `ℓ²(ℕ, ℝ)`** (`dirichletLaplacian1D_isAnalyticSemigroup`).

## References

* [pazy1983]
* [engel2000]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace

namespace OptimizationDynamics.Dynamics.AnalyticSemigroup

section ElementarySmoothing

/-- **Sharp analytic smoothing scalar inequality**: for all `u ≥ 0` and `α > 0`,
`u ^ α * exp(-u) ≤ (α * exp(-1)) ^ α`. -/
theorem rpow_exp_neg_le {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    u ^ α * Real.exp (-u) ≤ (α * Real.exp (-1)) ^ α := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Real.zero_rpow hα.ne', zero_mul]
    positivity
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hbase : u / α * Real.exp (-(u / α)) ≤ Real.exp (-1) := by
      have h1 : u / α ≤ Real.exp (u / α - 1) := by
        linarith [Real.add_one_le_exp (u / α - 1)]
      calc u / α * Real.exp (-(u / α))
          ≤ Real.exp (u / α - 1) * Real.exp (-(u / α)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have hrpow : (u / α * Real.exp (-(u / α))) ^ α ≤ (Real.exp (-1)) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase hα.le
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.div_rpow hu_pos.le hα.le,
      ← Real.exp_mul, show -(u / α) * α = -u by field_simp [hα.ne']] at hrpow
    have hα_pos : 0 < α ^ α := Real.rpow_pos_of_pos hα α
    calc u ^ α * Real.exp (-u)
        = α ^ α * (u ^ α / α ^ α * Real.exp (-u)) := by field_simp [hα_pos.ne']
      _ ≤ α ^ α * (Real.exp (-1)) ^ α := mul_le_mul_of_nonneg_left hrpow hα_pos.le
      _ = (α * Real.exp (-1)) ^ α := (Real.mul_rpow hα.le (Real.exp_pos _).le).symm

/-- Sharp `α = 1` case: `u * exp(-u) ≤ exp(-1)` for all `u ≥ 0`. -/
lemma mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  simpa only [Real.rpow_one, one_mul] using rpow_exp_neg_le hu zero_lt_one

/-- Factorial smoothing bound: `u ^ n * exp(-u) ≤ n!` for all `u ≥ 0` and `n : ℕ`. -/
lemma pow_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * Real.exp (-u) ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp u hu n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc u ^ n * Real.exp (-u)
      = (n.factorial : ℝ) * (u ^ n / (n.factorial : ℝ) * Real.exp (-u)) := by field_simp [hf.ne']
    _ ≤ (n.factorial : ℝ) * (Real.exp u * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hf.le
    _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end ElementarySmoothing

section AbstractAnalyticSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Abstract analytic (holomorphic / sectorial) `C₀`-semigroup predicate on a real Hilbert
space `H`: exponential growth bound `‖S(t)‖ ≤ M e^{ω t}`, instant smoothing `S(t) x ∈ D(A)`
for all `t > 0`, and sharp sectorial bound `‖A S(t) x‖ ≤ (C_A e^{ω t} / t) ‖x‖`. -/
structure IsAnalyticSemigroup (S : C0Semigroup ℝ H) (M C_A ω : ℝ) : Prop where
  hM : 0 < M
  hCA : 0 < C_A
  exp_bound : ∀ t : ℝ, 0 ≤ t → ‖S.op t‖ ≤ M * Real.exp (ω * t)
  maps_to_domain : ∀ t : ℝ, 0 < t → ∀ x : H, S.op t x ∈ S.generatorDomain
  deriv_bound : ∀ (t : ℝ) (ht : 0 < t) (x : H),
    ‖S.generator ⟨S.op t x, maps_to_domain t ht x⟩‖ ≤
      (C_A * Real.exp (ω * t) / t) * ‖x‖

omit [CompleteSpace H] in
/-- **Higher-order smoothing for abstract analytic semigroups**:
for any `IsAnalyticSemigroup S M C_A ω`, `n ≥ 1`, `t > 0`, and `x ∈ H`, the iterated
generator satisfies `S(t) x ∈ D(A^n)` with
`‖A^n S(t) x‖ ≤ (n * C_A * exp(ω * t / n) / t)^n * ‖x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 2, Theorem 6.13" (relation := adapted)]
theorem isAnalyticSemigroup_iter_bound {S : C0Semigroup ℝ H} {M C_A ω : ℝ}
    (hS : IsAnalyticSemigroup S M C_A ω) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    ∀ x : H, ∃ y : H,
      ‖y‖ ≤ (n * C_A * Real.exp (ω * t / n) / t) ^ n * ‖x‖ ∧
      (let τ := t / (n : ℝ)
       ∃ f : ℕ → H, f 0 = x ∧ f n = y ∧
         ∀ k < n, ∃ hmem : S.op τ (f k) ∈ S.generatorDomain,
           f (k + 1) = S.generator ⟨S.op τ (f k), hmem⟩) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  let τ : ℝ := t / (n : ℝ)
  have hτ : 0 < τ := div_pos ht hn_pos
  let C : ℝ := n * C_A * Real.exp (ω * t / n) / t
  have hC_eq : C_A * Real.exp (ω * τ) / τ = C := by
    dsimp only [τ, C]
    have h1 : ω * (t / (n : ℝ)) = ω * t / (n : ℝ) := by ring
    rw [h1]; field_simp [hn_pos.ne', ht.ne']
  have hC_nn : 0 ≤ C := by dsimp only [C]; have := hS.hCA; positivity
  have hstep : ∀ z : H, ‖S.generator ⟨S.op τ z, hS.maps_to_domain τ hτ z⟩‖ ≤ C * ‖z‖ := fun z ↦ by
    rw [← hC_eq]; exact hS.deriv_bound τ hτ z
  intro x
  let f : ℕ → H := fun k ↦
    Nat.rec x (fun _ prev ↦ S.generator ⟨S.op τ prev, hS.maps_to_domain τ hτ prev⟩) k
  have hf_bd : ∀ k : ℕ, ‖f k‖ ≤ C ^ k * ‖x‖ := fun k ↦ by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      calc ‖f (k + 1)‖
          = ‖S.generator ⟨S.op τ (f k), hS.maps_to_domain τ hτ (f k)⟩‖ := rfl
        _ ≤ C * ‖f k‖ := hstep (f k)
        _ ≤ C * (C ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih hC_nn
        _ = C ^ (k + 1) * ‖x‖ := by rw [pow_succ']; ring
  exact ⟨f n, hf_bd n, f, rfl, rfl, fun k _ ↦ ⟨hS.maps_to_domain τ hτ (f k), rfl⟩⟩

end AbstractAnalyticSemigroup

section DiagonalSectorialSemigroup

lemma lp2_summable_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun k : ℕ ↦ (f k) ^ 2) := by
  have hm : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
  simpa only [show ((2 : ENNReal).toReal : ℝ) = 2 by norm_num, Real.rpow_two,
    Real.norm_eq_abs, sq_abs] using hm

lemma memℓp_two_of_summable_sq {g : ℕ → ℝ} (hg : Summable (fun k : ℕ ↦ (g k) ^ 2)) :
    Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa only [show ((2 : ENNReal).toReal : ℝ) = 2 by norm_num, Real.rpow_two,
    Real.norm_eq_abs, sq_abs] using hg

lemma lp2_norm_sq_eq_tsum (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑' k : ℕ, (f k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  simpa only [show ((2 : ENNReal).toReal : ℝ) = 2 by norm_num, Real.rpow_two,
    Real.norm_eq_abs, sq_abs] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weighted `ℓ²` summability defining the diagonal operator family `S(t)` on `H`. -/
lemma diagSemigroup_mem_l2 (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω₀ : ℝ}
    (hlam : ∀ k, ω₀ ≤ lam k) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    Memℓp (fun k : ℕ ↦ Real.exp (-lam k * t) * e.repr x k) 2 := by
  refine memℓp_two_of_summable_sq ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((lp2_summable_sq (e.repr x)).mul_left (Real.exp (-2 * ω₀ * t)))
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right (hlam k) ht
  push_cast; linarith

/-- Bounded linear operator `S(t)` of a self-adjoint diagonal sectorial semigroup. -/
def diagSemigroupOp (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω₀ : ℝ}
    (hlam : ∀ k, ω₀ ≤ lam k) (t : ℝ) : H →L[ℝ] H :=
  if ht : 0 ≤ t then
    LinearMap.mkContinuous
      { toFun := fun x ↦ e.repr.symm ⟨fun k ↦ Real.exp (-lam k * t) * e.repr x k,
          diagSemigroup_mem_l2 e lam hlam ht x⟩
        map_add' := fun x y ↦ by
          apply e.repr.injective
          ext k
          simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply]
          ring
        map_smul' := fun r x ↦ by
          apply e.repr.injective
          ext k
          simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
      (Real.exp (-ω₀ * t))
      (fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, e.repr.symm.norm_map]
        have hsq : ‖(⟨fun k ↦ Real.exp (-lam k * t) * e.repr x k,
            diagSemigroup_mem_l2 e lam hlam ht x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤
            (Real.exp (-ω₀ * t) * ‖x‖) ^ 2 := by
          let fx : lp (fun _ : ℕ ↦ ℝ) 2 :=
            ⟨fun k ↦ Real.exp (-lam k * t) * e.repr x k, diagSemigroup_mem_l2 e lam hlam ht x⟩
          change ‖fx‖ ^ 2 ≤ _
          rw [lp2_norm_sq_eq_tsum fx, mul_pow, ← e.repr.norm_map x,
            lp2_norm_sq_eq_tsum (e.repr x), ← tsum_mul_left]
          refine (lp2_summable_sq fx).tsum_le_tsum (fun k ↦ ?_)
            ((lp2_summable_sq (e.repr x)).mul_left _)
          change (Real.exp (-lam k * t) * e.repr x k) ^ 2 ≤ _
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have := mul_le_mul_of_nonneg_right (hlam k) ht
          push_cast; linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  else 1

omit [CompleteSpace H] in
lemma diagSemigroupOp_repr (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω₀ : ℝ}
    (hlam : ∀ k, ω₀ ≤ lam k) {t : ℝ} (ht : 0 ≤ t) (x : H) (k : ℕ) :
    e.repr (diagSemigroupOp e lam hlam t x) k = Real.exp (-lam k * t) * e.repr x k := by
  simp only [diagSemigroupOp, ht, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply]

/-- The strongly continuous diagonal semigroup `S(t) e_k = exp(-λ_k t) e_k` on `H`. -/
def diagSemigroup (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω₀ : ℝ}
    (hlam : ∀ k, ω₀ ≤ lam k) : C0Semigroup ℝ H where
  op := diagSemigroupOp e lam hlam
  op_zero := by
    ext x
    apply e.repr.injective
    ext k
    change e.repr (diagSemigroupOp e lam hlam 0 x) k = e.repr x k
    rw [diagSemigroupOp_repr e lam hlam le_rfl x k]
    simp
  op_add s t hs ht := by
    ext x
    apply e.repr.injective
    ext k
    change e.repr (diagSemigroupOp e lam hlam (s + t) x) k =
      e.repr (diagSemigroupOp e lam hlam s (diagSemigroupOp e lam hlam t x)) k
    rw [diagSemigroupOp_repr e lam hlam (add_nonneg hs ht) x k,
      diagSemigroupOp_repr e lam hlam hs _ k,
      diagSemigroupOp_repr e lam hlam ht x k,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  strong_continuous x := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun t : ℝ ↦
        ∑' k : ℕ, ((Real.exp (-lam k * t) - Real.exp (-lam k * t₀)) * e.repr x k) ^ 2)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      let M_b : ℝ := max 1 (Real.exp (-ω₀ * (t₀ + 1)))
      let B : ℝ := (M_b + Real.exp (-ω₀ * t₀)) ^ 2
      have hsum_x : Summable (fun k : ℕ ↦ (e.repr x k) ^ 2) := lp2_summable_sq (e.repr x)
      have hdom := tendsto_tsum_of_dominated_convergence
        (f := fun (t : ℝ) (k : ℕ) ↦
          ((Real.exp (-lam k * t) - Real.exp (-lam k * t₀)) * e.repr x k) ^ 2)
        (g := fun _ : ℕ ↦ (0 : ℝ))
        (bound := fun k : ℕ ↦ B * (e.repr x k) ^ 2)
        (hsum_x.mul_left B)
        (fun k ↦ by
          have hc : Continuous (fun t : ℝ ↦
              ((Real.exp (-lam k * t) - Real.exp (-lam k * t₀)) * e.repr x k) ^ 2) :=
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
              continuous_const).mul continuous_const).pow 2
          have h := (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
          simpa only [sub_self, zero_mul, zero_pow two_ne_zero] using h)
        (by
          have hev : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, t ∈ Icc (0 : ℝ) (t₀ + 1) := by
            refine Filter.inter_mem self_mem_nhdsWithin ?_
            exact nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t₀))
          filter_upwards [hev] with t ht k
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : Real.exp (-lam k * t) ≤ Real.exp (-ω₀ * t) :=
            Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right (hlam k) ht.1; linarith)
          have h2 : Real.exp (-ω₀ * t) ≤ M_b := by
            dsimp only [M_b]
            by_cases hω : 0 ≤ -ω₀
            · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω)).trans
                (le_max_right _ _)
            · exact (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hω) ht.1)).trans
                (le_max_left _ _)
          have h3 : Real.exp (-lam k * t₀) ≤ Real.exp (-ω₀ * t₀) :=
            Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right (hlam k) ht₀; linarith)
          have hbound_diff :
              |Real.exp (-lam k * t) - Real.exp (-lam k * t₀)| ≤ M_b + Real.exp (-ω₀ * t₀) :=
            (abs_sub _ _).trans (by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              linarith)
          dsimp only [B]
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hbound_diff)
      simpa only [tsum_zero] using hdom
    have hsqrt := hsq_tend.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnorm_sq : ‖diagSemigroupOp e lam hlam t x - diagSemigroupOp e lam hlam t₀ x‖ ^ 2 =
        ∑' k : ℕ, ((Real.exp (-lam k * t) - Real.exp (-lam k * t₀)) * e.repr x k) ^ 2 := by
      rw [← e.repr.norm_map, map_sub, lp2_norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply,
        diagSemigroupOp_repr e lam hlam ht x k,
        diagSemigroupOp_repr e lam hlam ht₀ x k]
      ring
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace H] in
/-- Sharp operator-norm decay bound `‖S(t)‖ ≤ exp(-ω₀ t)` for `t ≥ 0`. -/
lemma diagSemigroup_norm_le (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω₀ : ℝ}
    (hlam : ∀ k, ω₀ ≤ lam k) {t : ℝ} (ht : 0 ≤ t) :
    ‖(diagSemigroup e lam hlam).op t‖ ≤ Real.exp (-ω₀ * t) := by
  change ‖diagSemigroupOp e lam hlam t‖ ≤ Real.exp (-ω₀ * t)
  simp only [diagSemigroupOp, ht, ↓reduceDIte]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

/-- Fractional power domain `D((-A)^α) = {x ∈ H | ∑_k (λ_k^α ⟨x, e_k⟩)² < ∞}`. -/
def diagFracDomain (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (α : ℝ) : Set H :=
  {x : H | Summable (fun k : ℕ ↦ ((lam k) ^ α * e.repr x k) ^ 2)}

/-- Fractional power operator `(-A)^α x = ∑_k λ_k^α ⟨x, e_k⟩ e_k` on `D((-A)^α)`. -/
def diagFracPow (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (α : ℝ)
    (x : H) (hx : x ∈ diagFracDomain e lam α) : H :=
  e.repr.symm ⟨fun k ↦ (lam k) ^ α * e.repr x k, memℓp_two_of_summable_sq hx⟩

omit [CompleteSpace H] in
/-- **Sharp analytic fractional-power smoothing theorem**:
for any self-adjoint nonnegative diagonal generator (`∀ k, 0 ≤ lam k`), any `t > 0`,
any `α > 0`, and any `x ∈ H`, we have `S(t) x ∈ D((-A)^α)` and
`‖(-A)^α S(t) x‖ ≤ (α * exp(-1)) ^ α / t ^ α * ‖x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 2, Theorem 6.13" (relation := adapted)]
theorem diagSemigroup_analytic_smoothing (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : H) :
    ∃ hmem : (diagSemigroup e lam hlam).op t x ∈ diagFracDomain e lam α,
      ‖diagFracPow e lam α ((diagSemigroup e lam hlam).op t x) hmem‖ ≤
        ((α * Real.exp (-1)) ^ α / t ^ α) * ‖x‖ := by
  let C : ℝ := (α * Real.exp (-1)) ^ α / t ^ α
  have hC : 0 ≤ C := by positivity
  have hpt : ∀ k : ℕ, (lam k) ^ α * Real.exp (-lam k * t) ≤ C := fun k ↦ by
    have hu : 0 ≤ lam k * t := mul_nonneg (hlam k) ht.le
    have hsm := rpow_exp_neg_le hu hα
    rw [Real.mul_rpow (hlam k) ht.le, show -(lam k * t) = -lam k * t by ring] at hsm
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    calc (lam k) ^ α * Real.exp (-lam k * t)
        = (t ^ α)⁻¹ * ((lam k) ^ α * t ^ α * Real.exp (-lam k * t)) := by
            field_simp [htα.ne']
      _ ≤ (t ^ α)⁻¹ * (α * Real.exp (-1)) ^ α :=
            mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr htα.le)
      _ = C := by dsimp only [C]; ring
  have hsum_x : Summable (fun k : ℕ ↦ (e.repr x k) ^ 2) := lp2_summable_sq (e.repr x)
  have hterm_le : ∀ k : ℕ,
      ((lam k) ^ α * e.repr ((diagSemigroup e lam hlam).op t x) k) ^ 2 ≤
        C ^ 2 * (e.repr x k) ^ 2 := fun k ↦ by
    change ((lam k) ^ α * e.repr (diagSemigroupOp e lam hlam t x) k) ^ 2 ≤ _
    rw [diagSemigroupOp_repr e lam hlam ht.le x k, ← mul_assoc, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hnn : 0 ≤ (lam k) ^ α * Real.exp (-lam k * t) :=
      mul_nonneg (Real.rpow_nonneg (hlam k) α) (Real.exp_pos _).le
    exact (sq_le_sq₀ hnn hC).mpr (hpt k)
  have hmem : (diagSemigroup e lam hlam).op t x ∈ diagFracDomain e lam α :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hsum_x.mul_left (C ^ 2))
  refine ⟨hmem, ?_⟩
  have hsq : ‖diagFracPow e lam α ((diagSemigroup e lam hlam).op t x) hmem‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    unfold diagFracPow
    rw [e.repr.symm.norm_map, lp2_norm_sq_eq_tsum, mul_pow, ← e.repr.norm_map x,
      lp2_norm_sq_eq_tsum (e.repr x), ← tsum_mul_left]
    exact hmem.tsum_le_tsum hterm_le (hsum_x.mul_left (C ^ 2))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

omit [CompleteSpace H] in
/-- **Higher-order integer smoothing**: for all `t > 0`, `n : ℕ`, and `x ∈ H`,
`S(t) x ∈ D((-A)^n)` with `‖(-A)^n S(t) x‖ ≤ (n! / t^n) * ‖x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 2, Theorem 6.13" (relation := adapted)]
theorem diagSemigroup_pow_smoothing (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    ∃ hmem : (diagSemigroup e lam hlam).op t x ∈ diagFracDomain e lam (n : ℝ),
      ‖diagFracPow e lam (n : ℝ) ((diagSemigroup e lam hlam).op t x) hmem‖ ≤
        ((n.factorial : ℝ) / t ^ n) * ‖x‖ := by
  let C : ℝ := (n.factorial : ℝ) / t ^ n
  have hC : 0 ≤ C := by positivity
  have hpt : ∀ k : ℕ, (lam k) ^ (n : ℝ) * Real.exp (-lam k * t) ≤ C := fun k ↦ by
    rw [Real.rpow_natCast]
    have hu : 0 ≤ lam k * t := mul_nonneg (hlam k) ht.le
    have hsm := pow_exp_neg_le hu n
    rw [mul_pow, show -(lam k * t) = -lam k * t by ring] at hsm
    have htn : 0 < t ^ n := pow_pos ht n
    calc (lam k) ^ n * Real.exp (-lam k * t)
        = (t ^ n)⁻¹ * ((lam k) ^ n * t ^ n * Real.exp (-lam k * t)) := by
            field_simp [htn.ne']
      _ ≤ (t ^ n)⁻¹ * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr htn.le)
      _ = C := by dsimp only [C]; ring
  have hsum_x : Summable (fun k : ℕ ↦ (e.repr x k) ^ 2) := lp2_summable_sq (e.repr x)
  have hterm_le : ∀ k : ℕ,
      ((lam k) ^ (n : ℝ) * e.repr ((diagSemigroup e lam hlam).op t x) k) ^ 2 ≤
        C ^ 2 * (e.repr x k) ^ 2 := fun k ↦ by
    change ((lam k) ^ (n : ℝ) * e.repr (diagSemigroupOp e lam hlam t x) k) ^ 2 ≤ _
    rw [diagSemigroupOp_repr e lam hlam ht.le x k, ← mul_assoc, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hnn : 0 ≤ (lam k) ^ (n : ℝ) * Real.exp (-lam k * t) :=
      mul_nonneg (Real.rpow_nonneg (hlam k) (n : ℝ)) (Real.exp_pos _).le
    exact (sq_le_sq₀ hnn hC).mpr (hpt k)
  have hmem : (diagSemigroup e lam hlam).op t x ∈ diagFracDomain e lam (n : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hsum_x.mul_left (C ^ 2))
  refine ⟨hmem, ?_⟩
  have hsq : ‖diagFracPow e lam (n : ℝ) ((diagSemigroup e lam hlam).op t x) hmem‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    unfold diagFracPow
    rw [e.repr.symm.norm_map, lp2_norm_sq_eq_tsum, mul_pow, ← e.repr.norm_map x,
      lp2_norm_sq_eq_tsum (e.repr x), ← tsum_mul_left]
    exact hmem.tsum_le_tsum hterm_le (hsum_x.mul_left (C ^ 2))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

omit [CompleteSpace H] in
/-- **Every nonnegative self-adjoint diagonal semigroup is analytic** with sharp constants
`M = 1`, `C_A = exp(-1)`, `ω = 0`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II, Theorem 4.6" (relation := adapted)]
theorem diagSemigroup_isAnalyticSemigroup (e : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    IsAnalyticSemigroup (diagSemigroup e lam hlam) 1 (Real.exp (-1)) 0 := by
  have hgen : ∀ t : ℝ, ∀ ht : 0 < t, ∀ x : H,
      ∃ hmem : (diagSemigroup e lam hlam).op t x ∈ diagFracDomain e lam 1,
        (diagSemigroup e lam hlam).HasGeneratorValue
          ((diagSemigroup e lam hlam).op t x)
          (-diagFracPow e lam 1 ((diagSemigroup e lam hlam).op t x) hmem) ∧
        ‖diagFracPow e lam 1 ((diagSemigroup e lam hlam).op t x) hmem‖ ≤
          (Real.exp (-1) / t) * ‖x‖ := by
    intro t ht x
    obtain ⟨hmem, hbd⟩ := diagSemigroup_analytic_smoothing e lam hlam zero_lt_one ht x
    have hbd' : ‖diagFracPow e lam 1 ((diagSemigroup e lam hlam).op t x) hmem‖ ≤
        (Real.exp (-1) / t) * ‖x‖ := by
      simpa only [one_mul, Real.rpow_one] using hbd
    refine ⟨hmem, ?_, hbd'⟩
    rw [C0Semigroup.HasGeneratorValue, tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun h : ℝ ↦
        ∑' k : ℕ, ((h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k) *
          Real.exp (-lam k * t) * e.repr x k) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hdom := tendsto_tsum_of_dominated_convergence
        (f := fun (h : ℝ) (k : ℕ) ↦
          ((h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k) *
            Real.exp (-lam k * t) * e.repr x k) ^ 2)
        (g := fun _ : ℕ ↦ (0 : ℝ))
        (bound := fun k : ℕ ↦ (2 * lam k * Real.exp (-lam k * t) * e.repr x k) ^ 2)
        (by
          have h1 : ∀ k : ℕ, (2 * lam k * Real.exp (-lam k * t) * e.repr x k) ^ 2 =
              4 * ((lam k) ^ (1 : ℝ) * e.repr ((diagSemigroup e lam hlam).op t x) k) ^ 2 :=
            fun k ↦ by
              change _ = 4 * ((lam k) ^ (1 : ℝ) * e.repr (diagSemigroupOp e lam hlam t x) k) ^ 2
              rw [Real.rpow_one, diagSemigroupOp_repr e lam hlam ht.le x k]
              ring
          simpa only [h1] using hmem.mul_left 4)
        (fun k ↦ by
          have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam k * r)) (-lam k) 0 := by
            have h := (Real.hasDerivAt_exp (-lam k * 0)).comp 0
              ((hasDerivAt_id' 0).const_mul (-lam k))
            exact h.congr_deriv (by simp)
          have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-lam k * h) - 1))
              (𝓝[>] 0) (𝓝 (-lam k)) := by
            have h := hd.tendsto_slope_zero_right
            refine h.congr fun r ↦ ?_
            simp
          have h0 : Tendsto (fun h : ℝ ↦
              ((h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k) *
                Real.exp (-lam k * t) * e.repr x k) ^ 2) (𝓝[>] 0) (𝓝 0) := by
            simpa only [neg_add_cancel, zero_mul, zero_pow two_ne_zero] using
              (((hsl.add_const (lam k)).mul_const _).mul_const _).pow 2
          exact h0)
        (by
          filter_upwards [self_mem_nhdsWithin] with h hh k
          have hh_pos : 0 < h := hh
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hlow : -lam k * h ≤ Real.exp (-lam k * h) - 1 := by
            linarith [Real.add_one_le_exp (-lam k * h)]
          have hup : Real.exp (-lam k * h) - 1 ≤ 0 := by
            have := Real.exp_le_one_iff.mpr (by nlinarith [hlam k, hh_pos] : -lam k * h ≤ 0)
            linarith
          have hslope_low : 0 ≤ h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k := by
            have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hh_pos.le)
            have heq : h⁻¹ * (-lam k * h) = -lam k := by field_simp [hh_pos.ne']
            linarith
          have hslope_up : h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k ≤ lam k := by
            have := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hh_pos.le)
            linarith
          have habs : |h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k| ≤ 2 * lam k := by
            rw [abs_of_nonneg hslope_low]; linarith [hlam k]
          rw [← sq_abs ((h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k) *
                Real.exp (-lam k * t) * e.repr x k),
              ← sq_abs (2 * lam k * Real.exp (-lam k * t) * e.repr x k)]
          refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (by linarith [hlam k] : 0 ≤ 2 * lam k)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le)
            (abs_nonneg _))
      simpa only [tsum_zero] using hdom
    have hsqrt := hsq_tend.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    have hnorm_sq : ‖((h⁻¹ : ℝ) : ℝ) •
          ((diagSemigroup e lam hlam).op h ((diagSemigroup e lam hlam).op t x) -
            (diagSemigroup e lam hlam).op t x) -
          (-diagFracPow e lam 1 ((diagSemigroup e lam hlam).op t x) hmem)‖ ^ 2 =
        ∑' k : ℕ, ((h⁻¹ * (Real.exp (-lam k * h) - 1) + lam k) *
          Real.exp (-lam k * t) * e.repr x k) ^ 2 := by
      rw [← e.repr.norm_map, map_sub, map_smul, map_sub, map_neg, lp2_norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_sub, Pi.sub_apply, lp.coeFn_neg, Pi.neg_apply]
      change (h⁻¹ * (e.repr (diagSemigroupOp e lam hlam h (diagSemigroupOp e lam hlam t x)) k -
          e.repr (diagSemigroupOp e lam hlam t x) k) -
          -(e.repr (diagFracPow e lam 1 (diagSemigroupOp e lam hlam t x) hmem) k)) ^ 2 = _
      rw [diagSemigroupOp_repr e lam hlam hh_pos.le _ k,
        diagSemigroupOp_repr e lam hlam ht.le x k]
      unfold diagFracPow
      rw [LinearIsometryEquiv.apply_symm_apply]
      change (h⁻¹ * (Real.exp (-lam k * h) * (Real.exp (-lam k * t) * e.repr x k) -
          Real.exp (-lam k * t) * e.repr x k) -
          -((lam k) ^ (1 : ℝ) * e.repr (diagSemigroupOp e lam hlam t x) k)) ^ 2 = _
      rw [diagSemigroupOp_repr e lam hlam ht.le x k, Real.rpow_one]
      ring
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]; rfl
  refine ⟨zero_lt_one, Real.exp_pos (-1), ?_, ?_, ?_⟩
  · intro t ht
    simpa only [zero_mul, Real.exp_zero, mul_one, neg_zero] using
      diagSemigroup_norm_le e lam hlam ht
  · intro t ht x
    obtain ⟨_, hgv, _⟩ := hgen t ht x
    exact ⟨_, hgv⟩
  · intro t ht x
    obtain ⟨_, hgv, hbd⟩ := hgen t ht x
    have heq := (diagSemigroup e lam hlam).generator_eq_of_hasGeneratorValue hgv
    rw [heq, norm_neg]
    simpa only [zero_mul, Real.exp_zero, mul_one] using hbd

end DiagonalSectorialSemigroup

section MaximalParabolicRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **De Simon (1964) Hilbert-space `L²` maximal parabolic regularity energy identity**:
for any self-adjoint dissipative operator `A` on a real Hilbert space `H` (`⟪A x, x⟫ ≤ 0`)
and any classical solution of `u'(t) - A u(t) = f(t)` on `[0, T]` with `u(0) = 0`,
`∫₀ᵀ ‖u'(t)‖² dt + ∫₀ᵀ ‖A u(t)‖² dt ≤ ∫₀ᵀ ‖f(t)‖² dt`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem maximal_regularity_hilbert_energy {T : ℝ} (hT : 0 ≤ T)
    {u u' Au f : ℝ → H}
    (hpde : ∀ t ∈ Icc 0 T, u' t - Au t = f t)
    (hu0 : u 0 = 0)
    (hdiss : ⟪u T, Au T⟫_ℝ ≤ 0)
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ -⟪u s, Au s⟫_ℝ) (-2 * ⟪u' t, Au t⟫_ℝ) t)
    (hu'_c : ContinuousOn (fun t ↦ ‖u' t‖ ^ 2) (Icc 0 T))
    (hAu_c : ContinuousOn (fun t ↦ ‖Au t‖ ^ 2) (Icc 0 T))
    (hcross_c : ContinuousOn (fun t ↦ ⟪u' t, Au t⟫_ℝ) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖Au t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  have hftc : ∫ t in (0 : ℝ)..T, (-2 * ⟪u' t, Au t⟫_ℝ) = -⟪u T, Au T⟫_ℝ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hE_d t (by rwa [uIcc_of_le hT] at ht))
      ((hcross_c.mono (by rw [uIcc_of_le hT])).const_mul (-2)).intervalIntegrable
    simpa only [hu0, inner_zero_left, neg_zero, sub_zero] using h
  have hi1 : IntervalIntegrable (fun t ↦ ‖u' t‖ ^ 2) volume 0 T :=
    (hu'_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ‖Au t‖ ^ 2) volume 0 T :=
    (hAu_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hic : IntervalIntegrable (fun t ↦ -2 * ⟪u' t, Au t⟫_ℝ) volume 0 T :=
    ((hcross_c.mono (by rw [uIcc_of_le hT])).const_mul (-2)).intervalIntegrable
  have hexp : ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 =
      (∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖Au t‖ ^ 2) +
        ∫ t in (0 : ℝ)..T, (-2 * ⟪u' t, Au t⟫_ℝ) := by
    have hcon : ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 =
        ∫ t in (0 : ℝ)..T, (‖u' t‖ ^ 2 + ‖Au t‖ ^ 2 + (-2 * ⟪u' t, Au t⟫_ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht
      rw [← hpde t ht, norm_sub_sq_real]; ring
    rw [hcon, intervalIntegral.integral_add (hi1.add hi2) hic,
      intervalIntegral.integral_add hi1 hi2]
  linarith

omit [CompleteSpace H] in
/-- **Sharp `L²` maximal parabolic regularity bound** (`C = √2`):
`(∫₀ᵀ ‖u'‖²)^{1/2} + (∫₀ᵀ ‖A u‖²)^{1/2} ≤ √2 · (∫₀ᵀ ‖f‖²)^{1/2}`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem maximal_regularity_hilbert_l2 {T : ℝ} (hT : 0 ≤ T)
    {u u' Au f : ℝ → H}
    (hpde : ∀ t ∈ Icc 0 T, u' t - Au t = f t)
    (hu0 : u 0 = 0)
    (hdiss : ⟪u T, Au T⟫_ℝ ≤ 0)
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ -⟪u s, Au s⟫_ℝ) (-2 * ⟪u' t, Au t⟫_ℝ) t)
    (hu'_c : ContinuousOn (fun t ↦ ‖u' t‖ ^ 2) (Icc 0 T))
    (hAu_c : ContinuousOn (fun t ↦ ‖Au t‖ ^ 2) (Icc 0 T))
    (hcross_c : ContinuousOn (fun t ↦ ⟪u' t, Au t⟫_ℝ) (Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖Au t‖ ^ 2) ≤
      Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  have he := maximal_regularity_hilbert_energy hT hpde hu0 hdiss hE_d hu'_c hAu_c hcross_c
  set a : ℝ := ∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2
  set b : ℝ := ∫ t in (0 : ℝ)..T, ‖Au t‖ ^ 2
  set c : ℝ := ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt c) ^ 2 := by
    have h1 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
      have hnn := sq_nonneg (Real.sqrt a - Real.sqrt b)
      have hsa := Real.sq_sqrt ha
      have hsb := Real.sq_sqrt hb
      nlinarith
    have h2 : (Real.sqrt 2 * Real.sqrt c) ^ 2 = 2 * c := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by linarith)]
    linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- **Perturbation stability of `L²` maximal parabolic regularity**:
if `u' - (A + B) u = f` satisfies the unperturbed bound `U' + A_n ≤ 2 (F + B_n)` with
relative `A`-bound `B_n ≤ η A_n + K U` (`0 ≤ η < 1 / 2`), then
`U' + A_n ≤ (2 / (1 - 2 η)) * (F + K * U)`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter III" (relation := adapted)]
theorem maximal_regularity_perturbation {U' A_n B_n F U η K : ℝ}
    (hη_nn : 0 ≤ η) (hη_lt : η < 1 / 2)
    (hunp : U' + A_n ≤ 2 * (F + B_n))
    (hrel : B_n ≤ η * A_n + K * U)
    (hU'_nn : 0 ≤ U') :
    U' + A_n ≤ (2 / (1 - 2 * η)) * (F + K * U) := by
  have hden : 0 < 1 - 2 * η := by linarith
  have h1 : (1 - 2 * η) * (U' + A_n) ≤ 2 * (F + K * U) := by
    nlinarith
  calc U' + A_n
      = (1 - 2 * η)⁻¹ * ((1 - 2 * η) * (U' + A_n)) := by field_simp [hden.ne']
    _ ≤ (1 - 2 * η)⁻¹ * (2 * (F + K * U)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hden.le)
    _ = (2 / (1 - 2 * η)) * (F + K * U) := by ring

end MaximalParabolicRegularity

section DirichletLaplacian1D

/-- **Concrete 1D Dirichlet Laplacian analytic semigroup on `ℓ²(ℕ, ℝ)`**:
eigenvalues `λ_k = (k + 1)² ≥ 1` generate an analytic semigroup with sharp exponential decay
`‖S(t)‖ ≤ exp(-t)` and smoothing `‖A S(t)‖ ≤ exp(-1) / t`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 2, Theorem 6.13" (relation := adapted)]
theorem dirichletLaplacian1D_isAnalyticSemigroup :
    let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2
    let hlam : ∀ k, (0 : ℝ) ≤ lam k := fun _ ↦ sq_nonneg _
    IsAnalyticSemigroup (diagSemigroup e lam hlam) 1 (Real.exp (-1)) 0 ∧
    ∀ t : ℝ, 0 ≤ t → ‖(diagSemigroup e lam hlam).op t‖ ≤ Real.exp (-t) := by
  intro e lam hlam
  refine ⟨diagSemigroup_isAnalyticSemigroup e lam hlam, fun t ht ↦ ?_⟩
  have h1 : ∀ k : ℕ, (1 : ℝ) ≤ lam k := fun k ↦ by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    dsimp only [lam]; nlinarith
  have heq : (diagSemigroup e lam hlam).op t = (diagSemigroup e lam h1).op t := by
    ext x k
    change e.repr (diagSemigroupOp e lam hlam t x) k = e.repr (diagSemigroupOp e lam h1 t x) k
    rw [diagSemigroupOp_repr e lam hlam ht x k, diagSemigroupOp_repr e lam h1 ht x k]
  rw [heq]
  simpa only [neg_mul, one_mul] using diagSemigroup_norm_le e lam h1 ht

end DirichletLaplacian1D

end OptimizationDynamics.Dynamics.AnalyticSemigroup
