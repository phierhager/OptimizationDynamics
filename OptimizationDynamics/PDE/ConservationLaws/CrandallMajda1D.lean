/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Crandall–Tartar Lemma and Crandall–Majda Monotone Conservation Schemes

This module formalizes the core discrete stability and entropy theory for 1D scalar conservation
laws `u_t + f(u)_x = 0` on periodic grids `Fin N → ℝ` (Crandall–Tartar 1980; Crandall–Majda 1980;
LeVeque 1992):

1. **Crandall–Tartar Lemma (1980)**:
   - For any mass-preserving map `G : (Fin N → ℝ) → (Fin N → ℝ)` (`∑ j, G u j = ∑ j, u j`),
     `crandall_tartar_iff`: **`G` is order-preserving ⟺ `G` is an `ℓ¹`-contraction**.
2. **Conservative 3-Point Monotone Finite-Difference Schemes**:
   `schemeStep lam g u j = u j - lam * (g (u j) (u (j + 1)) - g (u (j - 1)) (u j))`:
   - `schemeStep_mass_conserving`: exact discrete mass conservation `∑ j, u^{n+1}_j = ∑ j, u^n_j`.
   - `schemeStep_order_preserving`: monotonicity under the CFL condition `2 * lam * M ≤ 1`.
   - `schemeStep_l1_contraction`: exact `ℓ¹`-contraction via Crandall–Tartar.
   - `schemeStep_tvd`: exact Total Variation Diminishing `TV(u^{n+1}) ≤ TV(u^n)`.
   - `schemeStep_max_principle`: exact `ℓ^∞` discrete maximum principle.
   - `schemeStep_discrete_kruzkov_entropy`: exact Crandall–Majda discrete Kružkov cell-entropy
     inequality for every entropy level `k : ℝ`.
3. **Concrete Scheme Instantiations**:
   - **Upwind** (`upwindFlux c`, `c ≥ 0`).
   - **Lax–Friedrichs** (`laxFriedrichsFlux f α`) for any `L`-Lipschitz flux `f` (`L ≤ α`).
   - **Engquist–Osher** (`engquistOsherBurgers`) for Burgers flux `f(u) = u² / 2` on `[-R, R]`.
   - **Godunov** (`godunovBurgers`) for Burgers flux `f(u) = u² / 2` on `[-R, R]`.

Standard background references include [evans2010] and Crandall–Majda (1980) / Crandall–Tartar
(1980).
-/

@[expose] public section

noncomputable section

open BigOperators Finset

namespace OptimizationDynamics.PDE.ConservationLaws.CrandallMajda

section CrandallTartar

variable {N : ℕ}

/-- Discrete `ℓ¹` norm on periodic grid `Fin N → ℝ`. -/
def l1Norm (u : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |u j|

/-- Discrete total variation on periodic grid `Fin N → ℝ`. -/
def tvNorm [NeZero N] (u : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |u (j + 1) - u j|

/-- Exact identity `|a - b| = 2 * max a b - a - b`. -/
lemma abs_sub_eq_two_max (a b : ℝ) : |a - b| = 2 * max a b - a - b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- **Crandall–Tartar Lemma (forward direction)**:
every mass-preserving order-preserving map `G` on `Fin N → ℝ` is an `ℓ¹`-contraction. -/
@[main_result, folklore]
theorem crandall_tartar_imp_l1_contraction {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hmass : ∀ u, ∑ j : Fin N, G u j = ∑ j : Fin N, u j)
    (hmono : ∀ u v, (∀ j, u j ≤ v j) → ∀ j, G u j ≤ G v j)
    (u v : Fin N → ℝ) :
    l1Norm (fun j ↦ G u j - G v j) ≤ l1Norm (fun j ↦ u j - v j) := by
  let w : Fin N → ℝ := fun j ↦ max (u j) (v j)
  have hmax_le : ∀ j, max (G u j) (G v j) ≤ G w j := fun j ↦
    max_le (hmono u w (fun i ↦ le_max_left _ _) j) (hmono v w (fun i ↦ le_max_right _ _) j)
  unfold l1Norm
  calc ∑ j : Fin N, |G u j - G v j|
      = ∑ j : Fin N, (2 * max (G u j) (G v j) - G u j - G v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_sub_eq_two_max _ _
    _ ≤ ∑ j : Fin N, (2 * G w j - G u j - G v j) := by
        refine Finset.sum_le_sum fun j _ ↦ by linarith [hmax_le j]
    _ = 2 * ∑ j : Fin N, G w j - ∑ j : Fin N, G u j - ∑ j : Fin N, G v j := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * ∑ j : Fin N, w j - ∑ j : Fin N, u j - ∑ j : Fin N, v j := by
        rw [hmass w, hmass u, hmass v]
    _ = ∑ j : Fin N, (2 * w j - u j - v j) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin N, |u j - v j| := by
        refine Finset.sum_congr rfl fun j _ ↦ (abs_sub_eq_two_max _ _).symm

/-- **Crandall–Tartar Lemma (converse direction)**:
every mass-preserving `ℓ¹`-contraction on `Fin N → ℝ` is order-preserving. -/
theorem crandall_tartar_imp_order_preserving {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hmass : ∀ u, ∑ j : Fin N, G u j = ∑ j : Fin N, u j)
    (hcont : ∀ u v, l1Norm (fun j ↦ G u j - G v j) ≤ l1Norm (fun j ↦ u j - v j))
    {u v : Fin N → ℝ} (huv : ∀ j, u j ≤ v j) :
    ∀ j, G u j ≤ G v j := by
  have hrhs : l1Norm (fun j ↦ v j - u j) = ∑ j : Fin N, (v j - u j) := by
    unfold l1Norm
    exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (sub_nonneg.mpr (huv j))
  have hdiff_eq : ∑ j : Fin N, (G v j - G u j) = ∑ j : Fin N, (v j - u j) := by
    simp only [Finset.sum_sub_distrib, hmass v, hmass u]
  have hsum_nonpos : ∑ j : Fin N, (|G v j - G u j| - (G v j - G u j)) ≤ 0 := by
    have hc := hcont v u
    unfold l1Norm at hc hrhs
    dsimp only at hc hrhs
    rw [Finset.sum_sub_distrib, hdiff_eq, ← hrhs]
    linarith [hc]
  have hzero : ∀ j : Fin N, |G v j - G u j| - (G v j - G u j) = 0 := fun j ↦ by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ |G v i - G u i| - (G v i - G u i) :=
      fun i _ ↦ sub_nonneg.mpr (le_abs_self _)
    have heq0 : ∑ i : Fin N, (|G v i - G u i| - (G v i - G u i)) = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg hnn)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp heq0 j (Finset.mem_univ j)
  intro j
  have hj : |G v j - G u j| = G v j - G u j := sub_eq_zero.mp (hzero j)
  linarith [abs_nonneg (G v j - G u j)]

/-- **Crandall–Tartar Lemma (1980, exact equivalence)**:
a mass-preserving map on `Fin N → ℝ` is order-preserving iff it is an `ℓ¹`-contraction. -/
@[main_result, folklore]
theorem crandall_tartar_iff {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hmass : ∀ u, ∑ j : Fin N, G u j = ∑ j : Fin N, u j) :
    (∀ u v, (∀ j, u j ≤ v j) → ∀ j, G u j ≤ G v j) ↔
    (∀ u v, l1Norm (fun j ↦ G u j - G v j) ≤ l1Norm (fun j ↦ u j - v j)) :=
  ⟨fun h u v ↦ crandall_tartar_imp_l1_contraction hmass h u v,
   fun h _u _v huv ↦ crandall_tartar_imp_order_preserving hmass h huv⟩

end CrandallTartar

section MonotoneSchemes

/-- Admissible **monotone consistent Lipschitz numerical flux** `g(a, b)` for `f(u)` on `s : Set ℝ`
with one-sided Lipschitz constant `M`:
- `g u u = f u` (consistency),
- `g` is nondecreasing in its first argument and nonincreasing in its second,
- `g a₂ b - g a₁ b ≤ M (a₂ - a₁)` and `g a b₁ - g a b₂ ≤ M (b₂ - b₁)` on `s`. -/
structure IsMonotoneFluxOn (s : Set ℝ) (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (M : ℝ) : Prop where
  consistent : ∀ u, g u u = f u
  mono_left : ∀ {a₁ a₂ b}, a₁ ∈ s → a₂ ∈ s → b ∈ s → a₁ ≤ a₂ → g a₁ b ≤ g a₂ b
  anti_right : ∀ {a b₁ b₂}, a ∈ s → b₁ ∈ s → b₂ ∈ s → b₁ ≤ b₂ → g a b₂ ≤ g a b₁
  lip_left : ∀ {a₁ a₂ b}, a₁ ∈ s → a₂ ∈ s → b ∈ s → a₁ ≤ a₂ → g a₂ b - g a₁ b ≤ M * (a₂ - a₁)
  lip_right : ∀ {a b₁ b₂}, a ∈ s → b₁ ∈ s → b₂ ∈ s → b₁ ≤ b₂ → g a b₁ - g a b₂ ≤ M * (b₂ - b₁)

/-- Local 3-point conservative update `H(a, b, c) = b - lam * (g(b, c) - g(a, b))`. -/
def stencil (lam : ℝ) (g : ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  b - lam * (g b c - g a b)

/-- One step of the conservative 3-point finite-difference scheme on periodic grid `Fin N → ℝ`. -/
def schemeStep {N : ℕ} [NeZero N] (lam : ℝ) (g : ℝ → ℝ → ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  stencil lam g (u (j - 1)) (u j) (u (j + 1))

/-- **Exact stencil monotonicity** under the CFL condition `0 ≤ lam`, `2 * lam * M ≤ 1`. -/
lemma stencil_mono {s : Set ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M lam : ℝ}
    (hg : IsMonotoneFluxOn s g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb₁ : b₁ ∈ s) (hb₂ : b₂ ∈ s)
    (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    stencil lam g a₁ b₁ c₁ ≤ stencil lam g a₂ b₂ c₂ := by
  unfold stencil
  have h1 : g a₁ b₁ ≤ g a₂ b₁ := hg.mono_left ha₁ ha₂ hb₁ ha
  have h2 : g b₁ c₂ ≤ g b₁ c₁ := hg.anti_right hb₁ hc₁ hc₂ hc
  have h3 : g b₂ c₂ - g b₁ c₂ ≤ M * (b₂ - b₁) := hg.lip_left hb₁ hb₂ hc₂ hb
  have h4 : g a₂ b₁ - g a₂ b₂ ≤ M * (b₂ - b₁) := hg.lip_right ha₂ hb₁ hb₂ hb
  have hdiff : (g b₂ c₂ - g a₂ b₂) - (g b₁ c₁ - g a₁ b₁) ≤ 2 * M * (b₂ - b₁) := by
    linarith
  nlinarith

private lemma fin_sub_add_cancel {N : ℕ} [NeZero N] (j : Fin N) : j - 1 + 1 = j := by
  have hN : 0 < N := NeZero.pos N
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_sub, Fin.val_one']
  by_cases h1 : N = 1
  · subst h1; omega
  · have hmod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hj0 : j.1 = 0
    · rw [hj0, add_zero, Nat.mod_eq_of_lt (by omega : N - 1 < N),
        Nat.sub_add_cancel hN, Nat.mod_self]
    · have hge : N ≤ N - 1 + j.1 := by omega
      have hsub : (N - 1 + j.1) % N = j.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hge, show N - 1 + j.1 - N = j.1 - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hsub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]

private lemma fin_add_sub_cancel {N : ℕ} [NeZero N] (j : Fin N) : j + 1 - 1 = j := by
  have hN : 0 < N := NeZero.pos N
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_sub, Fin.val_one']
  by_cases h1 : N = 1
  · subst h1; omega
  · have hmod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlast : j.1 + 1 = N
    · rw [hlast, Nat.mod_self, add_zero, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < N),
        Nat.mod_eq_sub_mod (by omega : N ≤ N - 1 + (j.1 + 1)),
        show N - 1 + (j.1 + 1) - N = j.1 by omega, Nat.mod_eq_of_lt j.2]

/-- **Exact discrete mass conservation** for any conservative 3-point scheme on `Fin N`. -/
theorem schemeStep_mass_conserving {N : ℕ} [NeZero N] (lam : ℝ) (g : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) :
    ∑ j : Fin N, schemeStep lam g u j = ∑ j : Fin N, u j := by
  unfold schemeStep stencil
  let e : Fin N ≃ Fin N := ⟨fun j ↦ j - 1, fun j ↦ j + 1, fin_sub_add_cancel, fin_add_sub_cancel⟩
  have hshift : ∑ j : Fin N, g (u (j - 1)) (u j) = ∑ j : Fin N, g (u j) (u (j + 1)) := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Equiv.sum_comp e (fun j ↦ g (u j) (u (j + 1))))
    change g (u (j - 1)) (u j) = g (u (j - 1)) (u (j - 1 + 1))
    rw [fin_sub_add_cancel]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self,
    mul_zero, sub_zero]

/-- **Translation equivariance** of any 3-point scheme on periodic `Fin N`. -/
lemma schemeStep_shift_comm {N : ℕ} [NeZero N] (lam : ℝ) (g : ℝ → ℝ → ℝ) (u : Fin N → ℝ)
    (j : Fin N) :
    schemeStep lam g (fun i ↦ u (i + 1)) j = schemeStep lam g u (j + 1) := by
  unfold schemeStep
  dsimp only
  rw [fin_sub_add_cancel, fin_add_sub_cancel]

/-- **Global order preservation** for a monotone scheme on `s = univ`. -/
theorem schemeStep_order_preserving {N : ℕ} [NeZero N] {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M lam : ℝ}
    (hg : IsMonotoneFluxOn Set.univ g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    {u v : Fin N → ℝ} (huv : ∀ j, u j ≤ v j) (j : Fin N) :
    schemeStep lam g u j ≤ schemeStep lam g v j :=
  stencil_mono hg hlam hcfl trivial trivial trivial trivial trivial trivial
    (huv (j - 1)) (huv j) (huv (j + 1))

/-- **Exact `ℓ¹`-contraction** for any global monotone conservative scheme (via Crandall–Tartar). -/
@[main_result, folklore]
theorem schemeStep_l1_contraction {N : ℕ} [NeZero N] {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M lam : ℝ}
    (hg : IsMonotoneFluxOn Set.univ g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    (u v : Fin N → ℝ) :
    l1Norm (fun j ↦ schemeStep lam g u j - schemeStep lam g v j) ≤
      l1Norm (fun j ↦ u j - v j) :=
  crandall_tartar_imp_l1_contraction
    (schemeStep_mass_conserving lam g)
    (fun _ _ huv j ↦ schemeStep_order_preserving hg hlam hcfl huv j)
    u v

/-- **Exact Total Variation Diminishing (TVD) property**:
`TV(u^{n+1}) ≤ TV(u^n)` for every global monotone conservative scheme! -/
@[main_result, folklore]
theorem schemeStep_tvd {N : ℕ} [NeZero N] {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M lam : ℝ}
    (hg : IsMonotoneFluxOn Set.univ g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    (u : Fin N → ℝ) :
    tvNorm (schemeStep lam g u) ≤ tvNorm u := by
  let su : Fin N → ℝ := fun i ↦ u (i + 1)
  have heq : tvNorm (schemeStep lam g u) =
      l1Norm (fun j ↦ schemeStep lam g su j - schemeStep lam g u j) := by
    unfold tvNorm l1Norm
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [su]; rw [schemeStep_shift_comm lam g u j]
  rw [heq]
  exact schemeStep_l1_contraction hg hlam hcfl su u

/-- **Exact `ℓ^∞` discrete maximum principle** on any interval `Icc a b` (`a ≤ b`). -/
@[main_result, folklore]
theorem schemeStep_max_principle {N : ℕ} [NeZero N] {a b M lam : ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg : IsMonotoneFluxOn (Set.Icc a b) g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    (hab : a ≤ b) {u : Fin N → ℝ} (hu : ∀ j, u j ∈ Set.Icc a b) (j : Fin N) :
    schemeStep lam g u j ∈ Set.Icc a b := by
  have ha_fix : stencil lam g a a a = a := by
    unfold stencil; rw [hg.consistent, sub_self, mul_zero, sub_zero]
  have hb_fix : stencil lam g b b b = b := by
    unfold stencil; rw [hg.consistent, sub_self, mul_zero, sub_zero]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  exact ⟨ha_fix ▸ stencil_mono hg hlam hcfl ha_mem (hu _) ha_mem (hu _) ha_mem (hu _)
      (hu _).1 (hu _).1 (hu _).1,
    hb_fix ▸ stencil_mono hg hlam hcfl (hu _) hb_mem (hu _) hb_mem (hu _) hb_mem
      (hu _).2 (hu _).2 (hu _).2⟩

/-- Numerical Kružkov entropy flux `G_k(a, b) = g(max a k, max b k) - g(min a k, min b k)`. -/
def kruzkovNumFlux (g : ℝ → ℝ → ℝ) (k a b : ℝ) : ℝ :=
  g (max a k) (max b k) - g (min a k) (min b k)

/-- **Crandall–Majda (1980) discrete Kružkov cell-entropy inequality**:
for EVERY entropy level `k ∈ s` and every cell `j`,
`|u^{n+1}_j - k| - |u^n_j - k| + lam * (G_k(u^n_j, u^n_{j+1}) - G_k(u^n_{j-1}, u^n_j)) ≤ 0`! -/
@[main_result, folklore]
theorem schemeStep_discrete_kruzkov_entropy {N : ℕ} [NeZero N] {s : Set ℝ}
    {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M lam k : ℝ}
    (hg : IsMonotoneFluxOn s g f M) (hlam : 0 ≤ lam) (hcfl : 2 * lam * M ≤ 1)
    (hk : k ∈ s) {u : Fin N → ℝ} (hu : ∀ j, u j ∈ s) (j : Fin N) :
    |schemeStep lam g u j - k| - |u j - k| +
      lam * (kruzkovNumFlux g k (u j) (u (j + 1)) -
        kruzkovNumFlux g k (u (j - 1)) (u j)) ≤ 0 := by
  have hk_fix : stencil lam g k k k = k := by
    unfold stencil; rw [hg.consistent, sub_self, mul_zero, sub_zero]
  have hmax_mem : ∀ i, max (u i) k ∈ s := fun i ↦ by
    rcases le_total (u i) k with h | h
    · rw [max_eq_right h]; exact hk
    · rw [max_eq_left h]; exact hu i
  have hmin_mem : ∀ i, min (u i) k ∈ s := fun i ↦ by
    rcases le_total (u i) k with h | h
    · rw [min_eq_left h]; exact hu i
    · rw [min_eq_right h]; exact hk
  have hHmax : max (schemeStep lam g u j) k ≤
      stencil lam g (max (u (j - 1)) k) (max (u j) k) (max (u (j + 1)) k) :=
    max_le
      (stencil_mono hg hlam hcfl (hu _) (hmax_mem _) (hu _) (hmax_mem _) (hu _) (hmax_mem _)
        (le_max_left _ _) (le_max_left _ _) (le_max_left _ _))
      (by
        calc k = stencil lam g k k k := hk_fix.symm
          _ ≤ stencil lam g (max (u (j - 1)) k) (max (u j) k) (max (u (j + 1)) k) :=
            stencil_mono hg hlam hcfl hk (hmax_mem _) hk (hmax_mem _) hk (hmax_mem _)
              (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
  have hHmin : stencil lam g (min (u (j - 1)) k) (min (u j) k) (min (u (j + 1)) k) ≤
      min (schemeStep lam g u j) k :=
    le_min
      (stencil_mono hg hlam hcfl (hmin_mem _) (hu _) (hmin_mem _) (hu _) (hmin_mem _) (hu _)
        (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
      (by
        calc stencil lam g (min (u (j - 1)) k) (min (u j) k) (min (u (j + 1)) k)
            ≤ stencil lam g k k k :=
              stencil_mono hg hlam hcfl (hmin_mem _) hk (hmin_mem _) hk (hmin_mem _) hk
                (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
          _ = k := hk_fix)
  have h3 : max (schemeStep lam g u j) k - min (schemeStep lam g u j) k =
      |schemeStep lam g u j - k| := by
    rcases le_total (schemeStep lam g u j) k with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  have h4 : max (u j) k - min (u j) k = |u j - k| := by
    rcases le_total (u j) k with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  unfold stencil at hHmax hHmin
  unfold kruzkovNumFlux
  linarith

end MonotoneSchemes

section ConcreteSchemes

/-- **Upwind numerical flux** for linear advection `f(u) = c * u` (`c ≥ 0`). -/
def upwindFlux (c a _b : ℝ) : ℝ := c * a

theorem upwindFlux_isMonotone {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneFluxOn Set.univ (upwindFlux c) (fun u ↦ c * u) c where
  consistent _ := rfl
  mono_left _ _ _ h := mul_le_mul_of_nonneg_left h hc
  anti_right _ _ _ _ := le_rfl
  lip_left _ _ _ _ := by unfold upwindFlux; linarith
  lip_right _ _ _ h := by unfold upwindFlux; linarith [mul_nonneg hc (sub_nonneg.mpr h)]

/-- **Lax–Friedrichs numerical flux** for an arbitrary `α`-Lipschitz flux `f`. -/
def laxFriedrichsFlux (f : ℝ → ℝ) (α a b : ℝ) : ℝ :=
  (f a + f b) / 2 - (α / 2) * (b - a)

theorem laxFriedrichsFlux_isMonotone {f : ℝ → ℝ} {α : ℝ}
    (_hα : 0 ≤ α) (hlip : ∀ x y, |f x - f y| ≤ α * |x - y|) :
    IsMonotoneFluxOn Set.univ (laxFriedrichsFlux f α) f α where
  consistent u := by unfold laxFriedrichsFlux; ring
  mono_left {a₁ a₂ b} _ _ _ ha := by
    have h := (abs_le.mp (hlip a₂ a₁)).1
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h
    unfold laxFriedrichsFlux; linarith
  anti_right {a b₁ b₂} _ _ _ hb := by
    have h := (abs_le.mp (hlip b₂ b₁)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h
    unfold laxFriedrichsFlux; linarith
  lip_left {a₁ a₂ b} _ _ _ ha := by
    have h := (abs_le.mp (hlip a₂ a₁)).2
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h
    unfold laxFriedrichsFlux; linarith
  lip_right {a b₁ b₂} _ _ _ hb := by
    have h := (abs_le.mp (hlip b₂ b₁)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h
    unfold laxFriedrichsFlux; linarith

/-- **Engquist–Osher numerical flux** for inviscid Burgers `f(u) = u² / 2`. -/
def engquistOsherBurgers (a b : ℝ) : ℝ :=
  (max a 0) ^ 2 / 2 + (min b 0) ^ 2 / 2

theorem engquistOsherBurgers_isMonotone {R : ℝ} (hR : 0 ≤ R) :
    IsMonotoneFluxOn (Set.Icc (-R) R) engquistOsherBurgers (fun u ↦ u ^ 2 / 2) R where
  consistent u := by
    unfold engquistOsherBurgers
    rcases le_total u 0 with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  mono_left {a₁ a₂ b} _ _ _ ha := by
    unfold engquistOsherBurgers
    have hm : max a₁ 0 ≤ max a₂ 0 := max_le_max_right 0 ha
    nlinarith [le_max_right a₁ 0, le_max_right a₂ 0]
  anti_right {a b₁ b₂} _ _ _ hb := by
    unfold engquistOsherBurgers
    have hm : min b₁ 0 ≤ min b₂ 0 := min_le_min_right 0 hb
    nlinarith [min_le_right b₁ 0, min_le_right b₂ 0]
  lip_left {a₁ a₂ b} ha₁ ha₂ _ ha := by
    unfold engquistOsherBurgers
    have hm1 : 0 ≤ max a₁ 0 := le_max_right _ _
    have hm2 : max a₂ 0 ≤ R := max_le ha₂.2 hR
    have hm : max a₁ 0 ≤ max a₂ 0 := max_le_max_right 0 ha
    have hdiff : max a₂ 0 - max a₁ 0 ≤ a₂ - a₁ := by
      rcases le_total a₁ 0 with h1 | h1
      · rcases le_total a₂ 0 with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]; linarith
        · rw [max_eq_right h1, max_eq_left h2]; linarith
      · have h2 : 0 ≤ a₂ := h1.trans ha
        rw [max_eq_left h1, max_eq_left h2]
    have hsum : max a₂ 0 + max a₁ 0 ≤ 2 * R := by linarith
    have hfac : (max a₂ 0 ^ 2 / 2 - max a₁ 0 ^ 2 / 2) =
        ((max a₂ 0 + max a₁ 0) / 2) * (max a₂ 0 - max a₁ 0) := by ring
    have hprod := mul_nonneg (by linarith : 0 ≤ max a₂ 0 - max a₁ 0)
      (by linarith : 0 ≤ 2 * R - (max a₂ 0 + max a₁ 0))
    nlinarith
  lip_right {a b₁ b₂} _ hb₁ hb₂ hb := by
    unfold engquistOsherBurgers
    have hm1 : -R ≤ min b₁ 0 := le_min hb₁.1 (by linarith)
    have hm2 : min b₂ 0 ≤ 0 := min_le_right _ _
    have hm : min b₁ 0 ≤ min b₂ 0 := min_le_min_right 0 hb
    have hdiff : min b₂ 0 - min b₁ 0 ≤ b₂ - b₁ := by
      rcases le_total b₁ 0 with h1 | h1
      · rcases le_total b₂ 0 with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2]; linarith
      · have h2 : 0 ≤ b₂ := h1.trans hb
        rw [min_eq_right h1, min_eq_right h2]; linarith
    have hsum : -(2 * R) ≤ min b₁ 0 + min b₂ 0 := by linarith
    have hfac : (min b₁ 0 ^ 2 / 2 - min b₂ 0 ^ 2 / 2) =
        (-(min b₁ 0 + min b₂ 0) / 2) * (min b₂ 0 - min b₁ 0) := by ring
    have hprod := mul_nonneg (by linarith : 0 ≤ min b₂ 0 - min b₁ 0)
      (by linarith : 0 ≤ 2 * R + (min b₁ 0 + min b₂ 0))
    nlinarith

/-- **Godunov numerical flux** for inviscid Burgers `f(u) = u² / 2`. -/
def godunovBurgers (a b : ℝ) : ℝ :=
  max ((max a 0) ^ 2 / 2) ((min b 0) ^ 2 / 2)

theorem godunovBurgers_isMonotone {R : ℝ} (hR : 0 ≤ R) :
    IsMonotoneFluxOn (Set.Icc (-R) R) godunovBurgers (fun u ↦ u ^ 2 / 2) R where
  consistent u := by
    unfold godunovBurgers
    rcases le_total u 0 with h | h
    · rw [max_eq_right h, min_eq_left h]; simp only [ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      exact max_eq_right (by positivity)
    · rw [max_eq_left h, min_eq_right h]; simp only [ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      exact max_eq_left (by positivity)
  mono_left {a₁ a₂ b} _ _ _ ha := by
    unfold godunovBurgers
    refine max_le_max ?_ le_rfl
    have hm : max a₁ 0 ≤ max a₂ 0 := max_le_max_right 0 ha
    nlinarith [le_max_right a₁ 0, le_max_right a₂ 0]
  anti_right {a b₁ b₂} _ _ _ hb := by
    unfold godunovBurgers
    refine max_le_max le_rfl ?_
    have hm : min b₁ 0 ≤ min b₂ 0 := min_le_min_right 0 hb
    nlinarith [min_le_right b₁ 0, min_le_right b₂ 0]
  lip_left {a₁ a₂ b} ha₁ ha₂ hb ha := by
    have heo := (engquistOsherBurgers_isMonotone hR).lip_left ha₁ ha₂ hb ha
    unfold engquistOsherBurgers at heo
    unfold godunovBurgers
    rcases le_total ((max a₂ 0) ^ 2 / 2) ((min b 0) ^ 2 / 2) with h | h
    · rw [max_eq_right h]
      linarith [le_max_right ((max a₁ 0) ^ 2 / 2) ((min b 0) ^ 2 / 2),
        mul_nonneg hR (sub_nonneg.mpr ha)]
    · rw [max_eq_left h]
      linarith [le_max_left ((max a₁ 0) ^ 2 / 2) ((min b 0) ^ 2 / 2)]
  lip_right {a b₁ b₂} ha hb₁ hb₂ hb := by
    have heo := (engquistOsherBurgers_isMonotone hR).lip_right ha hb₁ hb₂ hb
    unfold engquistOsherBurgers at heo
    unfold godunovBurgers
    rcases le_total ((max a 0) ^ 2 / 2) ((min b₁ 0) ^ 2 / 2) with h | h
    · rw [max_eq_right h]
      linarith [le_max_right ((max a 0) ^ 2 / 2) ((min b₂ 0) ^ 2 / 2)]
    · rw [max_eq_left h]
      linarith [le_max_left ((max a 0) ^ 2 / 2) ((min b₂ 0) ^ 2 / 2),
        mul_nonneg hR (sub_nonneg.mpr hb)]

end ConcreteSchemes

end OptimizationDynamics.PDE.ConservationLaws.CrandallMajda
