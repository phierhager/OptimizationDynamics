# Theorem Authenticity Audit — `OptimizationDynamics` (`codex/lit-foundations`)

> **Auditor:** `@theorem-verifier` (strictly read-only on repo files)
> **Batch 1 Scope:** 20 files spanning `13ec67d`, `b607d32`, `70d624e`, `6b09c6a`, `a075a29`, and `432d274..472ae25` (29,911 lines total).
> **Gate Rule:** Kernel verification alone is insufficient. No literature result may be marked complete until both Lean kernel verification AND authenticity verification pass (`EQUIVALENT`, or `MORE GENERAL` **with** explicit classical corollary).
> **Citation Integrity Note:** Citations are verified against `docs/references.bib` and actual textbook/paper contents. Mismatched keys, wrong theorem numbers, and missing bibkeys are flagged explicitly.

---

## Executive Summary Table (Batch 1)

| # | File | Commit | Overall Verdict | Key Issue / Notes |
|---|------|--------|-------------------|-------------------|
| 1 | `PDE/Elliptic/DeGiorgiNashMoserComplete.lean` | `432d274` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `ContDiff ℝ 1 u` (not weak Sobolev `H¹_loc`), `d ≥ 3` only (misses `d = 2`), global `A` ellipticity/boundedness; wrong bib ref (`evans2010` §6.3 instead of Gilbarg–Trudinger Thm. 8.20/8.22). |
| 2 | `PDE/Elliptic/JohnNirenbergBMO.lean` | `a075a29` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `giaquinta_iteration_lemma` is `EQUIVALENT`; John–Nirenberg is dyadic-only on `[0,1)^d`; `moser_sup_bound_small_p0` & `moser_full_harnack_zero_hbmo` assume `ContDiff ℝ 1 u`, `d ≥ 3`, global `A`, global PDE. |
| 3 | `OptimalControl/Stochastic/ReflectedBSDEComplete.lean` | `6b09c6a` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Does **not** construct `(Y, Z, K)`! Assumes limit processes, regularity of `K`, backward SDE, `hlimY`, `hviol_bd`, `hflat_int`. `penalized_bsde_diff_identity` assumes `hpt_bound_eq`. **WRONG bibkey**: `elkaroui1987` ≠ El Karoui et al. (1997). |
| 4 | `OptimalControl/Stochastic/ReflectedBSDEExistence.lean` | `70d624e` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `reflected_bsde_of_penalized_limit` passes all solution fields as hypotheses; `exists_reflected_wiener_bsde_of_dom` covers only `K ≡ 0`. **WRONG bibkey**: `elkaroui1987`. `det_penalized_ode_and_jump` is `EQUIVALENT`. |
| 5 | `PDE/Parabolic/LerayHopfExistence2D.lean` | `b607d32` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `galerkin_ode_global_exists` is for bounded operators `A : E →L[ℝ] E`, `B : E →L[ℝ] E →L[ℝ] E` (Galerkin-only, no `N → ∞` limit to unbounded Stokes/NS weak solution). `ns_convection_limit_tendsto` & `leray_energy_lsc` assume `ContinuousOn` & convergence hypotheses. |
| 6 | `PDE/Parabolic/Ladyzhenskaya2DLerayHopf.lean` | `13ec67d` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `ladyzhenskaya_2d_dirichlet_box` assumes `C¹` on a rectangle (not `H₀¹(Ω)`). `ns_2d_leray_hopf_compactness` only extracts a subsequence in `L²(0,T;H)` assuming `hsol` + `hLady`; does not identify weak NS solution, energy inequality, or 2D uniqueness. |
| 7 | `Probability/GrossHypercontractivity.lean` | `6f6f762` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `gross_hypercontractivity_of_lsi` & `gross_lsi_of_hypercontractivity` are pure 1D ODE lemmas (no Markov semigroup/generator/Dirichlet form). `nelson_ou_hypercontractivity_*` assume `0 < m ≤ f ≤ M`, `C²`, bounded `f', f''` (missing `L^p` density extension). `bonami_beckner_hypercontractivity` misses `p = 1`. |
| 8 | `Foundations/MeasureTheory/Integral/BirkhoffErgodicTheorem.lean` | `500a3fb` | **EQUIVALENT** *(minor notes)* | Full von Neumann, Hopf–Garsia, and finite-measure Birkhoff–Khinchin + ergodic constant corollaries. Minor notes: add explicit `Measurable gStar` and optional σ-finite corollary. |
| 9 | `Foundations/Analysis/Normed/KreinRutmanTheorem.lean` | `74192cc` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `krein_rutman_weak` requires solid cone `interior K ≠ ∅` instead of total cone `closure (K - K) = E` (excludes `L^p₊`, `ℓ^p₊`, `c₀₊`). `krein_rutman_strong` proves only **geometric** simplicity (`finrank ker (r-T) = 1`), **not algebraic** simplicity (`ker (r-T)² = ker (r-T)`). Wrong textbook chapter (`brezis2011` Ch. 6). |
| 10 | `Probability/TalagrandKKLFriedgut.lean` | `50c4daa` | **EQUIVALENT** *(citation note)* | Faithful Boolean hypercube theorems (Poincaré, dual hypercontractive deriv, Talagrand, KKL, Friedgut `L²` & Boolean rounding). Unverified `kallenberg2021` Ch. 27 citation; missing primary bibkeys. |
| 11 | `Foundations/Analysis/Normed/CompactSelfAdjointSpectral.lean` | `8ba380b` | **LESS GENERAL / INCOMPLETE (partial)** | `exists_eigenvalue_eq_norm` & `compact_selfAdjoint_spectral` are **EQUIVALENT** (Brezis Thm. 6.11). `courant_fischer_max_min` & `weyl_eigenvalue_diff_le` assume positive semidefiniteness `hpos`, missing general compact self-adjoint operators. |
| 12 | `Foundations/MeasureTheory/Integral/KingmanSubadditiveErgodic.lean` | `84dd044` | **MORE GENERAL (missing classical corollary)** *(partial)* | Fekete & Kingman theorems are **EQUIVALENT** (finite measure). `furstenberg_kesten_lyapunov` generalizes `M_d(ℝ)` to `[NormedRing R] [NormOneClass R]`; add explicit `Matrix (Fin d) (Fin d) ℝ` corollary. |
| 13 | `PDE/Elliptic/CalderonZygmundLp.lean` | `2d0bcff` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `rieszTransform_strong_lp`, `calderon_zygmund_hessian_Lp`, `calderon_zygmund_hessian_Lp_real` are stated **only for Schwartz functions `𝓢`** (missing continuous extension to `L^p(ℝ^d)` / Sobolev `W^{2,p}(ℝ^d)`, bounded domains, and weak `(1,1)` for the exact Riesz transform). `calderon_zygmund_hessian_Linfty_fails` is `EQUIVALENT`. |
| 14 | `Foundations/Analysis/Normed/CompactSVDAndEckartYoung.lean` | `f4f57f0` | **EQUIVALENT** *(citation note)* | Full Hilbert-space compact SVD, polar decomposition, Eckart–Young–Mirsky (opNorm & HS), approximation numbers, Weyl perturbation, basis-independent HS norm. Citation note: `brezis2011` Ch. 6 does not cover SVD/Eckart–Young/Weyl. |
| 15 | `Foundations/MeasureTheory/Integral/DunfordPettisTheorem.lean` | `4e8db03` | **EQUIVALENT** *(finite-measure)* | Faithful de la Vallée-Poussin, Vitali convergence, Vitali–Hahn–Saks, and Dunford–Pettis iff + set-integral characterization on finite measure spaces (Brezis Thm. 4.30). Note: σ-finite case needs extra tightness condition. |
| 16 | `PDE/HamiltonJacobi/MultidimHomogenization.lean` | `30aa7c9` | **LESS GENERAL / INCOMPLETE (REJECTED)** *(partial + bug)* | **Bug**: `@[main_result]` at line 2683 is attached to `private theorem hasFDerivAt_neg_hjNormSq_sub_smul` instead of `homogenization_rate_discounted` (line 2712). `lpvEffHam_lipschitz` & `lpvEffHam_convex` assume pre-existing correctors `w₁, w₂, w_p`. `homogenization_tendstoUniformly` (3588) is a wrapper assuming `hrate`. `lpv_cell_problem_exists` & `lpv_discounted_rate` are `EQUIVALENT`. |
| 17 | `Foundations/MeasureTheory/Integral/PortmanteauAndKrylovBogoliubov.lean` | `3e299f1` | **EQUIVALENT** *(citation note)* | Full 5-way Portmanteau TFAE (+ l.s.c. Fatou), Lyapunov tightness, compact & Polish Foster–Lyapunov Krylov–Bogoliubov (map & Feller Markov kernel). Verify `kallenberg2021` Ch. 19 citation. |
| 18 | `PDE/Viscosity/StateConstrainedHJB.lean` | `8c597a8` | **LESS GENERAL / INCOMPLETE (REJECTED)** *(partial)* | `state_constrained_dpp` (1221) **assumes** the entire reverse/concatenation inequality `hconcat`! `ctrlValue_isConstrainedViscSol` (2087) **assumes** `hW_cont` and `hconst`. `soner_comparison_bounded` (526) is restricted to `IsCompact Ω` (classical Thm. 5.8 covers closed unbounded `Ω` with `BUC(Ω̄)`). |
| 19 | `Foundations/MeasureTheory/Integral/SignedRieszMarkov.lean` | `472ae25` | **EQUIVALENT** *(CRITICAL citation bug)* | Exact compact Hausdorff real signed & positive Riesz–Markov–Kakutani representation + uniqueness + exact TV norm (note: no LCH `C₀(X, ℝ)` or complex `C(K, ℂ)`). **WRONG citation**: `brezis2011` **Theorem 4.10** is reflexivity of `L^p` (`1 < p < ∞`), NOT Riesz–Markov–Kakutani! |
| 20 | `Foundations/Analysis/Normed/TraceClassAndSchatten.lean` | `b110109` | **EQUIVALENT** *(citation note)* | Full Ky Fan norms, Schatten `p`-norm triangle inequality (`1 ≤ p`), Mirsky–Eckart–Young (`0 < p`), basis-independent spectral trace, cyclicity, trace-norm duality, HS Cauchy–Schwarz. Citation note: `brezis2011` Ch. 6 does not cover Ky Fan / Schatten / trace duality. |

**Batch 1 Tally (20 files):**
- **EQUIVALENT:** 6 files (`BirkhoffErgodicTheorem`, `TalagrandKKLFriedgut`, `CompactSVDAndEckartYoung`, `DunfordPettisTheorem`, `PortmanteauAndKrylovBogoliubov`, `SignedRieszMarkov`*, `TraceClassAndSchatten` — actually **7** files, though `SignedRieszMarkov` has a **critical wrong theorem citation** requiring immediate metadata fix).
- **MORE GENERAL (missing classical corollary):** 1 file (`KingmanSubadditiveErgodic`, specifically `furstenberg_kesten_lyapunov`).
- **LESS GENERAL / INCOMPLETE (REJECTED):** **12 files** (`DeGiorgiNashMoserComplete`, `JohnNirenbergBMO`, `ReflectedBSDEComplete`, `ReflectedBSDEExistence`, `LerayHopfExistence2D`, `Ladyzhenskaya2DLerayHopf`, `GrossHypercontractivity`, `KreinRutmanTheorem`, `CompactSelfAdjointSpectral` [partial], `CalderonZygmundLp`, `MultidimHomogenization` [partial + misplaced `@[main_result]`], `StateConstrainedHJB` [partial]).

---

## Detailed Audit — Priority 1 (User's Explicit Examples)

### 1. `OptimizationDynamics/PDE/Elliptic/DeGiorgiNashMoserComplete.lean` (`432d274`)
**Literature Reference:** Gilbarg & Trudinger, *Elliptic Partial Differential Equations of Second Order* (2nd ed., 2001), Theorems 8.20 (Harnack inequality) & 8.22 (Hölder continuity); Moser (1961), *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14:577–591.
- **Citation Bug:** All `@[cite]` annotations point to `evans2010 "Section 6.3"` (which covers interior `H²` regularity for smooth/Lipschitz coefficients, **not** De Giorgi–Nash–Moser for measurable `L^∞` coefficients). `gilbargtrudinger2001` is missing from `docs/references.bib`.

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `moser_full_harnack_any_ball` (`:375`) | **LESS GENERAL / INCOMPLETE** | 1. **`ContDiff ℝ 1 u`** instead of weak Sobolev `u ∈ W^{1,2}_loc(Ω)` (`H¹_loc`).<br>2. **Dimension `n + 3` (`d ≥ 3`)** only — misses **`d = 2`** (Gilbarg–Trudinger Thm. 8.20 holds for all `d ≥ 2`).<br>3. **Global matrix hypotheses** `hA_ell`, `hA_bd` on all of `ℝ^d` instead of locally on the ball/domain.<br>4. **Global positivity** `∀ x, 0 < u x` and **global weak PDE** `hsol` on all of `ℝ^d` instead of on `B_{4R}(x₀)` (or `Ω`). |
| `moser_liouville_bddBelow` (`:462`), `moser_liouville_bddAbove` (`:522`) | **LESS GENERAL / INCOMPLETE** | Same `ContDiff ℝ 1 u` (instead of entire `H¹_loc` weak solution) and `d ≥ 3` (misses `d = 2`, where Liouville also holds!). |
| `moser_local_harnack_ball` (`:1616`) | **LESS GENERAL / INCOMPLETE** | 1. **`ContDiff ℝ 1 u`** instead of weak Sobolev `u ∈ W^{1,2}_loc(B)`.<br>2. **`d = n + 3 ≥ 3`** (misses `d = 2`).<br>3. **Global `hA_ell`, `hA_bd`** on all of `ℝ^d` instead of only on `euclBall x₀ (6 √d R)`.<br>4. Uses enlarged domain `euclBall x₀ (6 √d R)` (acceptable constant-factor dilation if noted, though Thm. 8.20 states `B_{4R}`). |
| `degiorgi_nash_moser_osc_decay` (`:2491`) & `degiorgi_nash_moser_pointwise_holder` (`:2719`) | **LESS GENERAL / INCOMPLETE** | 1. **`ContDiff ℝ 1 u`** — **fatal authenticity gap**: the entire point of De Giorgi–Nash–Moser (Thm. 8.22) is proving that a priori merely `W^{1,2}_loc` weak solutions (not even assumed continuous or locally bounded!) have a Hölder-continuous representative.<br>2. **`d = n + 3 ≥ 3`** (misses `d = 2`).<br>3. **Global `hA_ell`, `hA_bd`** on all of `ℝ^d` instead of locally on `euclBall z₀ R`. |

**Required Strengthening Action:**
1. Formulate weak solutions in local Sobolev space `W^{1,2}_loc(Ω)` (using Mathlib/repo weak gradients, not `ContDiff ℝ 1 u`), with `A` measurable and uniformly elliptic only on `Ω`.
2. Cover `d = 2` (using 2D Sobolev/Poincaré embedding `W^{1,2} ↪ L^q` for any `q > 2`, or Moser's dummy-variable extension `u(x₁, x₂, x₃) := u(x₁, x₂)` from `d = 2` to `d = 3`! **Tip:** lifting `u` and `A ⊕ lam·I₁` to `d = 3` immediately gives `d = 2` for free from `d = 3`!).
3. Add `gilbargtrudinger2001` (and `moser1961`) to `docs/references.bib` and fix `@[cite]`.

---

### 2. `OptimizationDynamics/PDE/Elliptic/JohnNirenbergBMO.lean` (`a075a29`)
**Literature Reference:** John & Nirenberg (1961), *On functions of bounded mean oscillation*, Comm. Pure Appl. Math. 14:415–426, Lemma 1; Giaquinta (1983), Ch. V, Lemma 3.1 (also Giusti, Lemma 6.1); Gilbarg & Trudinger (2001), Theorems 8.17 & 8.20.
- **Citation Bug:** Cites `evans2010 "Section 6.3"` for all 6 `@[main_result]` theorems.

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `john_nirenberg_level_decay` (`:108`), `john_nirenberg_exp_tail` (`:470`), `john_nirenberg_exp_integrable` (`:513`) | **LESS GENERAL / INCOMPLETE** | Assumes **dyadic** BMO bound on dyadic subcubes of `unitCube d` only (not arbitrary axis-parallel cubes / balls in `ℝ^d` or on a general cube `Q`). Note: John–Nirenberg (1961) Lemma 1 proves the bound for arbitrary cubes `Q` from the BMO seminorm over all subcubes of `Q` (though the dyadic version is exact on dyadic BMO). |
| `giaquinta_iteration_lemma` (`:653`) | **EQUIVALENT** *(citation fix)* | Exact match to Giaquinta (1983) Ch. V, Lemma 3.1 / Giusti Lemma 6.1 (`0 ≤ θ < 1`, `γ > 0`, `A, B ≥ 0`, bounded nonnegative `φ` on `[r₀, R₀]`). Fix citation from `evans2010 §6.3`. |
| `moser_sup_bound_small_p0` (`:758`) | **LESS GENERAL / INCOMPLETE** | `ContDiff ℝ 1 u` (not `W^{1,2}_loc`), `d ≥ 3` (misses `d = 2`), global `hA_ell`/`hA_bd`, global `hsub` on all of `ℝ^d` (should be local subsolution on `euclBall x₀ R`). |
| `moser_full_harnack_zero_hbmo` (`:1112`) | **LESS GENERAL / INCOMPLETE** | `ContDiff ℝ 1 u`, `d ≥ 3`, global `hA_ell`/`hA_bd`, global `hu_pos` and global `hsol` on `ℝ^d`, fixed ball `euclBall (1/2,...,1/2) (1/4)`. |

**Required Strengthening Action:**
- Add `johnnirenberg1961`, `giaquinta1983`, `gilbargtrudinger2001` to `docs/references.bib`.
- Either prove non-dyadic cube/ball John–Nirenberg or explicitly label the dyadic theorems as `dyadic_john_nirenberg_*`.
- Upgrade `moser_sup_bound_small_p0` and `moser_full_harnack_zero_hbmo` to `W^{1,2}_loc`, `d ≥ 2`, local `A`, local `u > 0`, and local weak PDE.

---

### 3. `OptimizationDynamics/OptimalControl/Stochastic/ReflectedBSDEComplete.lean` (`6b09c6a`)
**Literature Reference:** El Karoui, Kapoudjian, Pardoux, Peng, & Quenez (1997), *Reflected solutions of backward SDE's, and related obstacle problems for PDE's*, Ann. Probab. 25(2):702–737, Theorem 5.2 & Section 6 (eq. (6.11)).
- **CRITICAL CITATION BUG:** `@[cite elkaroui1987]` resolves in `docs/references.bib:1634` to **El Karoui, Nguyen, & Jeanblanc-Picqué (1987)**, *Compactification methods in the control of degenerate diffusions: existence of an optimal control*, Stochastics 20(3):169–219 — **completely wrong paper**!

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `penalized_skorokhod_pair_nonpos` (`:62`) | **EQUIVALENT** *(helper lemma)* | Exact pointwise identity `(y-S)(n(S-y)⁺) = -n((S-y)⁺)² ≤ 0`. Fix citation. |
| `penalized_cross_term_le` (`:81`) | **EQUIVALENT** *(helper lemma)* | Exact pointwise inequality eq. (6.11). Fix citation. |
| `penalized_bsde_diff_identity` (`:110`) | **LESS GENERAL / INCOMPLETE** | 1. **Assumes `hpt_bound_eq` as a hypothesis** (lines 119–124) and returns it unchanged as the first conjunct (lines 125–130), even though `penalized_pointwise_drift_bound` (`:170`) proves the pointwise version without being called inside it!<br>2. Does **not** absorb `(1/2)(Z_m - Z_n)²` or apply Grönwall to produce an actual `L²` Cauchy bound on `Z_m - Z_n` or `sup_t E[(Y_m - Y_n)²]`! |
| `monotone_l2_convergence` (`:215`) | **EQUIVALENT** *(standard DCT)* | Clean dominated `L²` convergence lemma for `Y₀ ≤ Y_n ≤ Y`. |
| `exists_reflected_wiener_bsde_complete` (`:261`) | **LESS GENERAL / INCOMPLETE** | **Assumes away the entire theorem!** It does **NOT** construct `(Y, Z, β, Y₀, K)` from `(f, ξ, S)`! Instead, it takes as explicit hypotheses: the limit processes `Y`, `Z`, `β`, `Y₀`, `K` (lines 264–266), `hinit_meas`, `hinit_mem`, `hK0`, `hK_mono`, `hK_cont`, `hK_adapt`, `hK_mem`, the backward equation `hproc`, driver equality `hdrv`, terminal condition `hterm`, continuity of gap `hgap_cont`, pointwise convergence `hlimY`, the uniform `O(1/n²)` violation decay `hviol_bd`, and the Skorokhod integral vanishing `hflat_int`! All it proves is `S ≤ Y` (Fatou on rationals + continuity) and `skorokhod_flat` (via compact minimum from `hflat_int`), plus calling `reflected_bsde_supermartingale_ineq`. |

**Required Strengthening Action:**
1. Register `elkaroui1997` in `docs/references.bib` and remove every bogus `@[cite elkaroui1987]`.
2. Actually prove El Karoui et al. (1997) Theorem 5.2: starting ONLY from Lipschitz `f` (`f(·,0,0) ∈ ℋ²`), `ξ ∈ L²(ℱ_T)`, and continuous adapted obstacle `S` with `E[sup_{t ≤ T} (S_t⁺)²] < ∞` and `S_T ≤ ξ`, **construct** the penalized sequence `(Y_n, Z_n, K_n)`, prove the uniform `L²` bound on `K_n(T)` and `sup_t |Y_n(t)|`, prove `Y_n ↑ Y` (via comparison theorem!), prove `E[∫₀ᵀ (S - Y_n)⁺²] → 0`, prove `(Y_n, Z_n, K_n)` is Cauchy in `𝒮² × ℋ² × 𝒮²` (actually eliminating `hpt_bound_eq` and applying Grönwall + BDG), pass to the limit to **construct** `(Y, Z, K)`, and prove continuity of `K`, `Y ≥ S`, and Skorokhod flatness `∫₀ᵀ (Y_t - S_t) dK_t = 0`!
3. Also prove uniqueness for general Lipschitz `f(t, ω, y, z)` (not only constant driver).

---

### 4. `OptimizationDynamics/OptimalControl/Stochastic/ReflectedBSDEExistence.lean` (`70d624e`)
**Literature Reference:** El Karoui et al. (1997), Ann. Probab. 25(2):702–737.
- **CRITICAL CITATION BUG:** `@[cite elkaroui1987]` (line 140) is the wrong paper (see #3 above).

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `penalizedDriver_mono_nat` (`:65`) | **EQUIVALENT** *(trivial lemma)* | Pointwise monotonicity of `f + n(S-y)⁺`. |
| `exists_penalized_sequence` (`:85`) | **EQUIVALENT** *(wrapper)* | Extracts `(Y_n, Z_n, β_n, Y₀_n)` from `existsUnique_penalized_wiener_bsde` by `choose`. |
| `penalized_violation_l2_le` (`:143`) | **LESS GENERAL / INCOMPLETE** | Assumes uniform bound `hK_bd : E[K_n(T)²] ≤ C` instead of deriving it from `(f, ξ, S)`. |
| `exists_reflected_wiener_bsde_of_dom` (`:183`) | **LESS GENERAL / INCOMPLETE** | Only covers the trivial case where the unpenalized BSDE stays above `S` (`K ≡ 0`). |
| `reflected_bsde_of_penalized_limit` (`:205`) | **LESS GENERAL / INCOMPLETE** | Passes virtually every field of `IsReflectedWienerBSDESolution` (`hK0`, `hK_mono`, `hK_cont`, `hK_adapt`, `hK_mem`, `hproc`, `hdrv`, `hterm`, `hlimY`, `hviol0`, `hflat`) directly as hypotheses! |
| `det_penalized_ode_and_jump` (`:268`) | **EQUIVALENT** *(counterexample)* | Clean exact closed-form deterministic penalized ODE demonstrating necessity of `S_T ≤ ξ`. |

**Required Strengthening Action:** Same as #3 — replace limit-assembly wrappers with genuine existence proof constructing `(Y, Z, K)` from El Karoui et al. (1997) hypotheses, and fix `elkaroui1987` → `elkaroui1997`.

---

### 5. `OptimizationDynamics/PDE/Parabolic/LerayHopfExistence2D.lean` (`b607d32`)
**Literature Reference:** Temam (1997), *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, Ch. III, Theorem 3.1 & Lemma 3.2 (also Temam 1977/2001 *Navier–Stokes Equations*, Ch. III, Thm. 3.1).

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `galerkin_ode_global_exists` (`:152`) | **LESS GENERAL / INCOMPLETE** | Finite-mode / **bounded-operator ODE only**: takes `A : E →L[ℝ] E` and `B : E →L[ℝ] E →L[ℝ] E` (bounded continuous operators into `E`, **not** unbounded Stokes `A : V → V*` or convection `B : V × V → V*`). Does **NOT** construct a sequence of Galerkin projections `u_N` in an infinite-dimensional Hilbert space `V ↪↪ H` or pass `N → ∞` to obtain an infinite-dimensional Leray–Hopf weak solution! |
| `ns_convection_limit_tendsto` (`:349`) | **LESS GENERAL / INCOMPLETE** | Assumes `ContinuousOn (u n)`, `ContinuousOn uLim`, `ContinuousOn v`, pointwise-in-time `htest_bd`, and explicit strong convergence `hstrong` (does not handle Bochner `L²(0,T;V)` weak limits or derive `htest_bd` from 2D Ladyzhenskaya / Gagliardo–Nirenberg!). |
| `leray_energy_lsc` (`:503`) | **LESS GENERAL / INCOMPLETE** | Assumes `ContinuousOn` and explicit `hweak : ∫ ⟪u_n, uLim⟫ → ∫ ‖uLim‖²`; elementary Hilbert-space weak l.s.c. lemma, not the Leray–Hopf energy inequality of a constructed weak solution. |
| `fourier_triad_global_exists` (`:565`) | **EQUIVALENT** *(3-mode toy ODE)* | Valid concrete benchmark on `EuclideanSpace ℝ (Fin 3)`, NOT a PDE weak solution. |

**Required Strengthening Action:**
Construct an actual **infinite-dimensional 2D Leray–Hopf weak solution** on a bounded domain `Ω ⊆ ℝ²` (or 2D torus `𝕋²`): given `u₀ ∈ H`, `f ∈ L²(0, T; V')`, construct the `N`-mode Faedo–Galerkin approximations `u_N` using the Stokes eigenbasis, apply uniform energy bounds + 2D Ladyzhenskaya + Aubin–Lions to extract `u ∈ L^∞(0, T; H) ∩ L²(0, T; V)` with `u' ∈ L²(0, T; V')`, pass to the limit `N → ∞` in the weak formulation for all `v ∈ V` and `φ ∈ C_c^∞([0, T))`, verify `u(0) = u₀`, `u ∈ C([0, T]; H)`, the energy equality, and **2D uniqueness** (Temam Ch. III, Thm. 3.1 & 3.2)!

---

### 6. `OptimizationDynamics/PDE/Parabolic/Ladyzhenskaya2DLerayHopf.lean` (`13ec67d`)
**Literature Reference:** Temam (1997), Ch. III, Theorem 3.1 & Lemma 3.3; Ladyzhenskaya (1959).

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `sup_sq_le_two_l2_deriv_1d` (`:119`), `sup_sq_le_general_1d` (`:164`) | **LESS GENERAL / INCOMPLETE** | Assumes `C¹` (`HasDerivAt` + `ContinuousOn f'`) rather than Sobolev `H¹(a, b)` / `W^{1,2}(a, b)`. |
| `ladyzhenskaya_2d_dirichlet_box` (`:270`) | **LESS GENERAL / INCOMPLETE** | Assumes `C¹` function on a rectangle `[a₁, b₁] × [a₂, b₂]` vanishing on `{x = a₁} ∪ {y = a₂}`, rather than `u ∈ H₀¹(Ω)` for arbitrary open `Ω ⊆ ℝ²` (missing density extension from `C_c^∞` to `H₀¹`). |
| `galerkin_ns_uniform_energy_bounds` (`:452`) | **LESS GENERAL / INCOMPLETE** | Assumes a sequence of smooth `IsNSEvolutionCurve` curves (not constructed). |
| `ns_2d_leray_hopf_compactness` (`:494`) | **LESS GENERAL / INCOMPLETE** | Only invokes `AubinLions.aubin_lions_lp` to get a strongly `L²(0,T;H)`-convergent subsequence `ι(u (φ n)) → w`, assuming `hsol`, `hinit`, `hforce`, and `hLady` are already provided. Does **NOT** prove `w ∈ L²(0,T;V)`, does **NOT** prove `w` solves the 2D weak Navier–Stokes equation, does **NOT** verify the initial condition `w(0) = u₀`, energy inequality, or uniqueness. |

**Required Strengthening Action:**
Extend `ladyzhenskaya_2d_dirichlet_box` to `H₀¹(Ω)` via density (and connect to `H¹(𝕋²)` if targeting periodic 2D NS), and combine with #5 to produce a genuine infinite-dimensional weak solution existence + uniqueness theorem.

---

## Detailed Audit — Priority 2 (Remaining 14 Commits in `432d274..472ae25`)

### 7. `OptimizationDynamics/Probability/GrossHypercontractivity.lean` (`6f6f762`)
**Literature Reference:** Gross (1975), *Logarithmic Sobolev inequalities*, Amer. J. Math. 97(4):1061–1083; Nelson (1973), *The free Markoff field*, J. Funct. Anal. 12:211–227; Bonami (1970); Beckner (1975).
- **Citation Note:** Cites `kallenberg2021 "Chapter 27"` — `gross1975`, `nelson1973`, `bonami1970`, `beckner1975` are missing from `docs/references.bib`.

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `gross_hypercontractivity_of_lsi` (`:236`) | **LESS GENERAL / INCOMPLETE** | Pure 1D real-variable ODE lemma taking `M, E, D : ℝ → ℝ` and the differential inequality `hM_d : m' ≤ (q'/q)(D + M log M) - (4(q-1)/q) E` directly as hypotheses! Does **NOT** formalize a Markov semigroup `(P_t, μ)`, generator `L`, Dirichlet form `ℰ(f, f)`, or prove `‖P_t f‖_{q(t)} ≤ ‖f‖_p` for `f ∈ L^p(μ)`! |
| `gross_lsi_of_hypercontractivity` (`:301`) | **LESS GENERAL / INCOMPLETE** | Pure 1D derivative-at-0 lemma taking `hM_d0` and `hhc` as hypotheses; does **NOT** derive `Ent_μ(f²) ≤ 2 c ℰ(f, f)` for a Markov semigroup! |
| `two_point_gross_lemma` (`:340`) | **EQUIVALENT** | Exact Gross (1975) Lemma 2.2. |
| `bonami_beckner_hypercontractivity` (`:630`) | **LESS GENERAL (minor)** | Requires `1 < p` (excludes boundary `p = 1`, where `ρ = 0` and `T₀ f = 𝔼 f` holds by Jensen). Otherwise exact for all `n : ℕ`, `1 < p ≤ q < ∞`, `0 ≤ ρ ≤ √((p-1)/(q-1))`. |
| `bonami_beckner_l4_l2_degree` (`:775`) | **EQUIVALENT** | Exact `‖f‖₄ ≤ 3^{k/2} ‖f‖₂` for degree-`≤ k` Boolean functions. |
| `nelson_ou_hypercontractivity_1d` (`:904`) & `nelson_ou_hypercontractivity_pi` (`:1292`) | **LESS GENERAL / INCOMPLETE** | Assume `0 < m ≤ f ≤ M`, `C²` via `HasDerivAt`, and uniform bounds `|f'| ≤ C₁`, `|f''| ≤ C₂`! Classical Nelson (1973) OU hypercontractivity holds for **all** `f ∈ L^p(γ_d)` (and `1 ≤ p ≤ q < ∞`). Missing density extension from positive bounded `C²` functions to `L^p(γ_d)`! |

**Required Strengthening Action:**
1. Extend `nelson_ou_hypercontractivity_1d` and `nelson_ou_hypercontractivity_pi` to ALL `f ∈ L^p(γ_d)` via truncation + Gaussian mollification / density + Fatou's lemma.
2. Instantiate/derive Gross equivalence for an actual Markov semigroup (e.g., finite-state Markov semigroup or OU semigroup) rather than only abstract `M, E, D : ℝ → ℝ`.
3. Add `p = 1` case to `bonami_beckner_hypercontractivity`.

---

### 8. `OptimizationDynamics/Foundations/MeasureTheory/Integral/BirkhoffErgodicTheorem.lean` (`500a3fb`)
**Literature Reference:** Birkhoff (1931), von Neumann (1932), Hopf (1937) / Garsia (1965); Kallenberg (2021) Ch. 10; Brezis (2011) Ch. 5.

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `ker_id_sub_eq_ker_id_sub_adjoint` (`:75`) | **EQUIVALENT** | General Hilbert space over `[RCLike 𝕜]`, contraction `‖T‖ ≤ 1`. |
| `von_neumann_mean_ergodic` (`:107`) | **EQUIVALENT** | Exact Riesz contraction proof on arbitrary complete Hilbert space. |
| `von_neumann_l2_ergodic` (`:241`) | **EQUIVALENT** | Arbitrary measure space (no finiteness assumed!), `Lp ℂ 2 μ`. |
| `hopf_maximal_ergodic_lemma` (`:288`), `hopf_maximal_ergodic_sup` (`:368`) | **EQUIVALENT** | Arbitrary measure space, arbitrary `Integrable g μ`. |
| `maximal_ergodic_weak_one_one` (`:412`) | **EQUIVALENT** *(finite measure)* | Exact weak `(1,1)` maximal inequality. |
| `birkhoff_ergodic_pointwise_and_l1` (`:849`) | **EQUIVALENT** *(minor notes)* | Matches standard finite-measure Birkhoff–Khinchin theorem (`Integrable gStar μ`, `gStar ∘ f =ᵐ gStar`, a.e. convergence, `L¹` convergence, `∫_A gStar = ∫_A g` for invariant measurable `A`). Minor recommendations: (1) include `Measurable gStar` (or `gStar =ᵐ μ[g | invariantSigma]`) explicitly in conclusion; (2) note/add σ-finite extension if claiming full Halmos/Krengel σ-finite form. |
| `birkhoff_ergodic_ae_const` (`:1106`), `birkhoff_ergodic_ae_const_complex` (`:1126`) | **EQUIVALENT** | Exact ergodic probability-measure corollaries (real & complex). |

---

### 9. `OptimizationDynamics/Foundations/Analysis/Normed/KreinRutmanTheorem.lean` (`74192cc`)
**Literature Reference:** Krein & Rutman (1948), *Linear operators leaving invariant a cone in a Banach space*, Uspekhi Mat. Nauk 3:3–95 (AMS Transl. Ser. 1, Vol. 10, 1962), Theorems 6.1 & 6.3; Deimling (1985), *Nonlinear Functional Analysis*, Theorems 19.2 & 19.3; Jentzsch (1912).
- **Citation Bug:** Cites `brezis2011 "Ch. 6"` — Brezis (2011) Ch. 6 does **not** prove the Krein–Rutman theorem.

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `hasSum_neumann_resolvent` (`:408`), `resolvent_mem_cone` (`:482`) | **EQUIVALENT** *(helpers)* | Standard Neumann series and positive resolvent for `r(T) < λ`. |
| `krein_rutman_weak` (`:1097`) | **LESS GENERAL / INCOMPLETE** | **Assumes `hsolid : (interior (K : Set E)).Nonempty`!** Classical Krein–Rutman (1948, Thm. 6.1; Deimling Thm. 19.2) holds for ANY **total** closed convex cone (`closure (K - K) = E`), **NOT** merely solid cones! Requiring nonempty interior excludes `L^p₊` (`1 ≤ p < ∞`), `ℓ^p₊`, `c₀₊`, and most Banach lattices in PDE/probability! |
| `krein_rutman_pos_radius` (`:1242`) | **EQUIVALENT** *(helper)* | Valid positivity of spectral radius for strongly positive operators. |
| `krein_rutman_strong` (`:1318`) | **LESS GENERAL / INCOMPLETE** | Proves only **geometric** simplicity (`Module.finrank ℝ (LinearMap.ker (r • 1 - T).toLinearMap) = 1`, `:1327`, and dual `:1331`). **MISSING algebraic simplicity** (`ker ((r • 1 - T) ^ 2) = ker (r • 1 - T)` / algebraic multiplicity = 1), which is a headline part of the Strong Krein–Rutman Theorem (Deimling Thm. 19.3 / Schaefer / Zeidler)! Note: uniqueness of positive eigenpair (`μ = r`, `w = c • v`) IS proved. |

**Required Strengthening Action:**
1. Prove `krein_rutman_weak` for **total** cones `closure (K - K) = E` (and keep solid-cone version as a corollary if desired).
2. Add **algebraic simplicity** `LinearMap.ker ((r • 1 - T) ^ 2) = LinearMap.ker (r • 1 - T)` (and dual) to `krein_rutman_strong`!
3. Register `kreinrutman1948` / `deimling1985` in `docs/references.bib`.

---

### 10. `OptimizationDynamics/Probability/TalagrandKKLFriedgut.lean` (`50c4daa`)
**Literature Reference:** Talagrand (1994), *On Russo's approximate zero-one law*, Ann. Probab. 22:1576–1587; Kahn, Kalai, & Linial (1988), *The influence of variables on Boolean functions*, FOCS 1988; Friedgut (1998), *Boolean functions with low average sensitivity depend on few coordinates*, Combinatorica 18(1):27–35.
- **Citation Note:** All 8 `@[main_result]` theorems cite `kallenberg2021 "Chapter 27"`. Verify chapter number and add primary bibkeys (`talagrand1994`, `kkl1988`, `friedgut1998`).

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `boolean_poincare` (`:379`) | **EQUIVALENT** | Exact `Var(f) ≤ I(f)` for all `f : (Fin n → Bool) → ℝ`. |
| `dual_hypercontractive_deriv` (`:487`) | **EQUIVALENT** | Exact for `1 < p ≤ 2`. |
| `talagrand_variance_ineq` (`:673`), `talagrand_variance_ineq_bool` (`:848`) | **EQUIVALENT** | Exact `L¹–L²` Talagrand variance inequality (constants 4 and 8). Note: check `0 / 0 = 0` convention in Lean makes zero-influence terms vanish cleanly as expected (`0 ≤ Var` when `f` is constant). |
| `kkl_total_influence_lower` (`:927`), `kkl_max_influence` (`:967`) | **EQUIVALENT** | Exact for all `n ≥ 1`, `|f| = 1`, explicit constant `1/16`. |
| `friedgut_junta_theorem` (`:1037`), `friedgut_junta_theorem_bool` (`:1244`) | **EQUIVALENT** | Exact `L²` and Boolean-valued `ℙ(f ≠ h) ≤ ε` junta theorems with `|J| ≤ exp(22 I(f) / ε)`. |

---

### 11. `OptimizationDynamics/Foundations/Analysis/Normed/CompactSelfAdjointSpectral.lean` (`8ba380b`)
**Literature Reference:** Brezis (2011), Theorem 6.11 (Hilbert–Schmidt spectral theorem for compact self-adjoint operators); Courant–Fischer min-max & Weyl inequality (Reed & Simon Vol. I / Kato / Lax).

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `exists_eigenvalue_eq_norm` (`:116`) | **EQUIVALENT** | Arbitrary complete Hilbert space over `[RCLike 𝕜]`, `T ≠ 0`. |
| `compact_selfAdjoint_spectral` (`:822`) | **EQUIVALENT** | Faithful to Brezis Theorem 6.11 (orthonormal eigenvectors, nonzero real eigenvalues descending in `|μ|`, `→ 0`, finite multiplicity for `λ ≠ 0`, exact expansion of `T x`, kernel characterization, `‖T‖ = ⨆ |μ i|`). |
| `spectralSqrt_spec` (`:1064`) | **EQUIVALENT** | Positive compact self-adjoint square root `S² = T`. |
| `courant_fischer_max_min` (`:1131`) | **LESS GENERAL / INCOMPLETE** | Requires **`hpos : ∀ x, 0 ≤ re ⟪T x, x⟫`** (positive semidefinite operators only!). Classical Courant–Fischer holds for **ALL** compact self-adjoint operators (without positivity — for the descending positive eigenvalues `μ_k⁺` and ascending negative eigenvalues `μ_k⁻`). |
| `weyl_eigenvalue_diff_le` (`:1317`) | **LESS GENERAL / INCOMPLETE** | Requires **`hpos_T` and `hpos_S`** (both positive semidefinite!). Classical Weyl inequality holds for all compact self-adjoint operators `T, S`. |

**Required Strengthening Action:**
Generalize `courant_fischer_max_min` and `weyl_eigenvalue_diff_le` to arbitrary compact self-adjoint operators (without `hpos`), keeping positive-operator versions as corollaries if helpful.

---

### 12. `OptimizationDynamics/Foundations/MeasureTheory/Integral/KingmanSubadditiveErgodic.lean` (`84dd044`)
**Literature Reference:** Fekete (1923); Kingman (1968, 1973), *Subadditive ergodic theory*, Ann. Probab. 1(6):883–909; Furstenberg & Kesten (1960), *Products of random matrices*, Ann. Math. Statist. 31:457–469; Kallenberg (2021) Ch. 10.

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `fekete_subadditive_ereal` (`:339`), `fekete_subadditive_tendsto` (`:452`) | **EQUIVALENT** | Exact Fekete lemma in `EReal` and bounded real form. |
| `kingman_nonpos_subadditive_ergodic` (`:496`), `kingman_subadditive_ergodic` (`:1426`) | **EQUIVALENT** | Exact finite-measure Kingman theorem (`Measurable gStar`, `gStar ≠ ⊤`, `gStar ∘ f =ᵐ gStar`, a.e. `EReal` convergence, plus under `∫ g_n ≥ -C n`: `Integrable (toReal)`, a.e. real convergence, `L¹` convergence, `∫ g_n / n → ∫ gStar`). |
| `kingman_ergodic_ae_const` (`:1599`) | **EQUIVALENT** | Exact ergodic probability-measure corollary. |
| `furstenberg_kesten_lyapunov` (`:1690`) | **MORE GENERAL (missing classical corollary)** | Generalizes classical `GL_d` / `M_d(ℝ)` Furstenberg–Kesten (1960) to any `[NormedRing R] [NormOneClass R]`, with `Integrable (posLog ‖A x‖)`. **Missing explicit classical corollary** for `Matrix (Fin d) (Fin d) ℝ` (with an appropriate submultiplicative operator/L¹/L^∞ matrix norm satisfying `NormOneClass`, e.g., `Matrix.linftyOpNormedRing` or `ContinuousLinearMap` operator norm). |
| `furstenberg_kesten_ergodic_const` (`:1881`) | **MORE GENERAL (missing classical corollary)** | Same: add explicit `Matrix (Fin d) (Fin d) ℝ` corollary. |

**Required Strengthening Action:**
Add explicit `Matrix (Fin d) (Fin d) ℝ` (real `d × d` random matrices) corollaries of `furstenberg_kesten_lyapunov` and `furstenberg_kesten_ergodic_const`.

---

### 13. `OptimizationDynamics/PDE/Elliptic/CalderonZygmundLp.lean` (`2d0bcff`)
**Literature Reference:** Calderón & Zygmund (1952), *On the existence of certain singular integrals*, Acta Math. 88:85–139; Stein (1970), *Singular Integrals and Differentiability Properties of Functions*, Ch. II–III; Gilbarg & Trudinger (2001), Theorem 9.9, Corollary 9.10, Theorem 9.11.
- **Citation Note:** Cites `evans2010 "Section 6.3"` and `brezis2011 "Theorem 4.13"`. Neither is the Calderón–Zygmund `L^p` Hessian theorem (Evans §6.3 is `L²` energy estimates; Gilbarg–Trudinger Ch. 9 and Stein Ch. II–III are the canonical sources).

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `miranda_talenti_l2_eq_real` (`:454`) | **LESS GENERAL** | Stated only on Schwartz functions `𝓢(ℝ^d, ℝ)` (missing `W^{2,2}(ℝ^d)` / bounded convex domains). |
| `fourier_rieszKernelReg` (`:1065`), `rieszKernelReg_hormander` (`:1587`), `rieszKernel_hormander` (`:1604`) | **EQUIVALENT** *(kernels)* | Exact Fourier multiplier identity and Hörmander condition for all `d ≥ 1`. |
| `rieszConv_weak_one_one` (`:1855`) | **LESS GENERAL** | Weak `(1,1)` estimate proved for regularized convolution `rieszConv j δ` (`0 < δ < 1`) with uniform constant `rieszWeakConst d`, **not** passed to the limit for the exact singular Riesz transform `R_j f` on `L¹(ℝ^d)`. |
| `rieszTransform_strong_lp` (`:2954`) | **LESS GENERAL / INCOMPLETE** | Stated **ONLY for Schwartz functions `f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`**! Missing the continuous linear extension to a bounded operator `R_j : L^p(ℝ^d, ℂ) →L[ℂ] L^p(ℝ^d, ℂ)` for all `1 < p < ∞`. |
| `rieszTransform_eq_kernel_off_support` (`:3014`) | **LESS GENERAL** | Compactly supported Schwartz functions only. |
| `calderon_zygmund_hessian_Lp` (`:3092`), `calderon_zygmund_hessian_Lp_real` (`:3271`) | **LESS GENERAL / INCOMPLETE** | Stated **ONLY for Schwartz functions `u : 𝓢(ℝ^d, ℂ/ℝ)`**! Classical Gilbarg–Trudinger Theorem 9.9 / Corollary 9.10 holds for **ALL `u ∈ W^{2,p}(ℝ^d)`** (and `u ∈ W^{2,2}_loc ∩ L^p` with `Δu ∈ L^p`, plus interior `L^p` estimates on bounded domains `Ω` in Thm. 9.11)! Note also: `hp1 : 1 < p` is fine since `ENNReal.ofReal p < ⊤` for all `p : ℝ`. |
| `calderon_zygmund_hessian_Linfty_fails` (`:3296`) | **EQUIVALENT** | Exact `L^∞` failure counterexample in `d = 2` (even for Schwartz functions, which makes the failure *stronger*). |

**Required Strengthening Action:**
1. Extend `rieszTransform_strong_lp` from `𝓢` to `Lp ℂ (ENNReal.ofReal p) volume` (`1 < p < ∞`) via density of `𝓢` in `L^p`.
2. Extend `calderon_zygmund_hessian_Lp` / `calderon_zygmund_hessian_Lp_real` to `W^{2,p}(ℝ^d)` (weak derivatives) — Gilbarg–Trudinger Cor. 9.10.
3. Add `gilbargtrudinger2001` and `stein1970` to `docs/references.bib` and fix `@[cite]`.

---

### 14. `OptimizationDynamics/Foundations/Analysis/Normed/CompactSVDAndEckartYoung.lean` (`f4f57f0`)
**Literature Reference:** Schmidt (1907); Eckart & Young (1936); Mirsky (1960); Weyl (1912); Gohberg & Krein (1969), Ch. II.
- **Citation Note:** Cites `brezis2011 "Ch. 6"` — Brezis Ch. 6 covers compact self-adjoint spectral theory, not SVD / polar decomposition / Eckart–Young–Mirsky / Weyl / Hilbert–Schmidt norms.

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `compact_svd` (`:316`) | **EQUIVALENT** | Complete Hilbert spaces `H₁, H₂` over `[RCLike 𝕜]`, no separability/finite-rank assumption. |
| `polar_decomposition` (`:469`) | **EQUIVALENT** | Exact unique partial isometry `U` with `T = U |T|`, zero on `ker T`, isometric on `(ker T)ᗮ`, exact projection formulas for `U† U` and `U U†`. |
| `eckart_young_opNorm` (`:988`), `singVal_eq_inf_rank_le` (`:1001`) | **EQUIVALENT** | Exact optimal rank-`≤ k` approximation & approximation-number characterization for all `k : ℕ`. |
| `weyl_singVal_diff_le` (`:1096`) | **EQUIVALENT** | Exact `|σ_k(T) - σ_k(S)| ≤ ‖T - S‖` for all compact `T, S` and all `k : ℕ`. |
| `hsNormSqENN_eq_tsum_basis` (`:1222`), `eckart_young_hilbertSchmidt` (`:1330`) | **EQUIVALENT** | Basis independence over arbitrary (even uncountable) `HilbertBasis` and exact optimal rank-`≤ k` approximation in HS norm. |

---

### 15. `OptimizationDynamics/Foundations/MeasureTheory/Integral/DunfordPettisTheorem.lean` (`4e8db03`)
**Literature Reference:** Brezis (2011), Theorem 4.30 (p. 115); Dunford & Pettis (1940); Kallenberg (2021) Ch. 4. *(Verified: Brezis Theorem 4.30 IS Dunford–Pettis!)*

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `delaValleePoussin_iff` (`:221`) | **EQUIVALENT** | Exact iff characterization with nonnegative monotone convex superlinear `φ` on `[0, ∞)` (`[IsFiniteMeasure μ]`). |
| `vitali_convergence_iff` (`:500`) | **EQUIVALENT** | Exact iff between `L¹` convergence and convergence in measure + UI (`[IsFiniteMeasure μ]`). |
| `vhs_unifIntegrable_of_setIntegral_tendsto` (`:574`) | **EQUIVALENT** | Exact Vitali–Hahn–Saks UI conclusion on finite measure spaces. |
| `ui_imp_weakly_seq_compact` (`:920`), `dunford_pettis_iff` (`:1176`) | **EQUIVALENT** *(finite measure)* | Exact full iff on `[IsFiniteMeasure μ]` (boundedness is included in Mathlib's `UniformIntegrable`). Note: σ-finite/infinite measure Dunford–Pettis additionally requires uniform tightness outside finite-measure sets. |
| `dunford_pettis_set_integral_iff` (`:1240`) | **EQUIVALENT** *(finite measure)* | Exact weak convergence in `L¹(μ)` iff set-integral convergence on measurable sets under UI. |

---

### 16. `OptimizationDynamics/PDE/HamiltonJacobi/MultidimHomogenization.lean` (`30aa7c9`)
**Literature Reference:** Lions, Papanicolaou, & Varadhan (1987), *Homogenization of Hamilton–Jacobi equations*; Evans (1992), *Periodic homogenisation of certain fully nonlinear partial differential equations*, Proc. Roy. Soc. Edinburgh Sect. A 120:245–265; Capuzzo-Dolcetta & Ishii (2001), *On the rate of convergence in homogenization of Hamilton–Jacobi equations*, Indiana Univ. Math. J. 50:1113–1129; Bardi & Capuzzo-Dolcetta (1997), Ch. VI.
- **ANNOTATION BUG:** At line **2683**, `@[main_result, cite bardi1997 "Chapter VI, O(eps^(1/3)) quantitative periodic homogenization rate" (relation := adapted)]` is accidentally attached to `private theorem hasFDerivAt_neg_hjNormSq_sub_smul` (line 2686) instead of `theorem homogenization_rate_discounted` (line 2712)!

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `visc_lipschitz_of_coercive` (`:602`), `comparison_discounted_periodic` (`:657`), `lpv_discounted_exists` (`:833`) | **EQUIVALENT** | Clean periodic discounted comparison & Perron existence. |
| `lpv_ergodic_const_unique` (`:1506`), `lpv_cell_problem_exists` (`:1565`), `lpv_discounted_rate` (`:1823`) | **EQUIVALENT** | Exact LPV (1987) ergodic cell problem existence, uniqueness of ergodic constant, and `O(δ)` ergodic approximation rate. |
| `lpvEffHam_lipschitz` (`:1997`), `lpvEffHam_convex` (`:2061`) | **LESS GENERAL / INCOMPLETE** | Assume pre-existing Lipschitz periodic correctors `w₁, w₂` (and `w_p`) solving `H(y, p_i + Dw_i) = c_i` as explicit hypotheses instead of deriving their existence from `lpv_cell_problem_exists` under coercivity + continuity of `H`! |
| `hasFDerivAt_neg_hjNormSq_sub_smul` (`:2686`) | **MISPLACED `@[main_result]`** | Private derivative helper wrongly tagged `@[main_result]`; move attribute to `homogenization_rate_discounted` (`:2712`)! |
| `homogenization_rate_discounted` (`:2712`) | **EQUIVALENT** *(quantitative rate, missing tag)* | Matches Capuzzo-Dolcetta–Ishii (2001) `O(ε^{1/3})` rate (joint Lipschitz `H`, bounded `uε`, bounded Lipschitz `u₀`, coercivity of `H`). Note: classical qualitative LPV (1987) only requires coercivity + continuity + periodicity of `H` (without joint Lipschitz `H` or a priori `hu₀_lip`). |
| `homogenization_tendstoUniformly` (`:3588`) | **LESS GENERAL / INCOMPLETE** | Merely a 10-line wrapper assuming `hrate : ∀ ε ∈ Ioc 0 1, ∀ x, |uε ε x - u₀ x| ≤ C * ε^(1/3)` directly (unused `_H`, `_f`, `_hC`!). Should invoke `homogenization_rate_discounted` directly from the PDE hypotheses. |

**Required Strengthening Action:**
1. Move `@[main_result, cite ...]` from line 2683 (`private theorem hasFDerivAt_neg_hjNormSq_sub_smul`) to line 2712 (`homogenization_rate_discounted`).
2. Add corrector-free corollaries for `lpvEffHam_lipschitz` and `lpvEffHam_convex` using `lpv_cell_problem_exists`.
3. Wire `homogenization_tendstoUniformly` directly to the PDE hypotheses of `homogenization_rate_discounted` (instead of assuming `hrate`).

---

### 17. `OptimizationDynamics/Foundations/MeasureTheory/Integral/PortmanteauAndKrylovBogoliubov.lean` (`3e299f1`)
**Literature Reference:** Billingsley (1999), Thm. 2.1 (Portmanteau); Krylov & Bogoliubov (1937); Hairer & Mattingly / Meyn & Tweedie (Foster–Lyapunov); Kallenberg (2021) Ch. 5 & Ch. 19.
- **Citation Note:** Verify exact chapter number of `kallenberg2021` for Krylov–Bogoliubov (Ch. 19 citation was not independently verified against Kallenberg 3rd ed. TOC).

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `portmanteau_tfae` (`:70`) | **EQUIVALENT** | Exact 5-way TFAE on metric Borel spaces (`Tendsto μs atTop (𝓝 μ)` IS `C_b` convergence in Mathlib; bounded Lipschitz, closed limsup, open liminf, null-frontier). Note: l.s.c. Fatou is proved separately (`lintegral_le_liminf_of_lsc`). |
| `lintegral_le_liminf_of_lsc` (`:165`), `lintegral_le_limsup_of_lsc_clusterPt` (`:377`) | **EQUIVALENT** | General filter `L`, arbitrary `LowerSemicontinuous V : E → ℝ≥0∞`. |
| `isTightMeasureSet_of_lyapunov` (`:402`) | **EQUIVALENT** | Clean Lyapunov tightness via Markov inequality. |
| `krylov_bogoliubov_kernel_compact` (`:638`), `krylov_bogoliubov_kernel_lyapunov` (`:660`) | **EQUIVALENT** | Exact compact metric and Polish Foster–Lyapunov Krylov–Bogoliubov for Feller Markov kernels (with stationary moment bound `∫⁻ V dμ ≤ C / (1 - α)`). |
| `krylov_bogoliubov_map_compact` (`:765`), `krylov_bogoliubov_map_lyapunov` (`:785`) | **EQUIVALENT** | Exact deterministic map counterparts. |

---

### 18. `OptimizationDynamics/PDE/Viscosity/StateConstrainedHJB.lean` (`8c597a8`)
**Literature Reference:** Soner (1986), *Optimal control with state-space constraint I*, SIAM J. Control Optim. 24(3):552–561; Bardi & Capuzzo-Dolcetta (1997), Ch. IV, §5, Theorems 5.2 & 5.8.

| Declaration (`file:line`) | Verdict | Exact Gap vs. Original Literature |
|---|---|---|
| `hasInwardCone_of_convex` (`:461`) | **EQUIVALENT** | Convex sets with nonempty interior satisfy Soner's inward cone condition. |
| `soner_comparison_bounded` (`:526`), `soner_uniqueness_bounded` (`:878`), `soner_comparison_convex` (`:900`) | **LESS GENERAL / INCOMPLETE** | Restricted to **compact** domains `IsCompact Ω`! Classical Soner (1986) / Bardi & Capuzzo-Dolcetta Ch. IV Thm. 5.8 covers **closed** (possibly unbounded) domains `Ω` with bounded uniformly continuous solutions `u, v ∈ BUC(Ω̄)`. (On compact domains, matches Thm. 5.8 faithfully.) |
| `state_constrained_dpp` (`:1221`) | **LESS GENERAL / INCOMPLETE** | **REJECTED**: takes the entire non-trivial reverse/concatenation inequality `hconcat : ∀ τ : ViableTraj Ω f x₀, (∫_0^h ...) + e^{-λh} V(τ.x h) ≤ V(x₀)` as an explicit hypothesis (lines 1229–1231)! Only proves the trivial splitting half `V(x₀) ≤ rhs`. |
| `ctrlValue_isConstrainedSubsol` (`:1457`) | **EQUIVALENT** *(conditional on `hviable`)* | Proves the subsolution property directly without assuming `hconcat`. |
| `ctrlValue_isConstrainedSupersol` (`:1800`) | **LESS GENERAL / INCOMPLETE** | Assumes `hconst : ∀ x₀ ∈ interior Ω, ∀ a : A, ∃ h₀ > 0, ∃ τ : ViableTraj Ω f x₀, ∀ s ∈ Icc 0 h₀, τ.α s = a` (short-time constant-control viability at every interior point), rather than deriving it from Picard–Lindelöf / ODE existence under `hf_lip`! |
| `ctrlValue_isConstrainedViscSol` (`:2087`) | **LESS GENERAL / INCOMPLETE** | **Assumes `hW_cont : ContinuousOn (ctrlValue Ω f r lam) Ω`** (line 2095) AND `hconst` (line 2097)! Continuity of the value function on `Ω̄` is a substantive theorem in Bardi & Capuzzo-Dolcetta Ch. IV §5 (requiring inward-pointing dynamics / controllability), not a free hypothesis. |

**Required Strengthening Action:**
1. Prove trajectory concatenation inside `state_constrained_dpp` to eliminate `hconcat` completely.
2. Derive `hconst` from Picard–Lindelöf under `hf_lip` in `ctrlValue_isConstrainedSupersol` and `ctrlValue_isConstrainedViscSol`.
3. Prove `ContinuousOn (ctrlValue Ω f r lam) Ω` under Soner's controllability condition instead of assuming `hW_cont`.
4. Extend `soner_comparison_bounded` to closed unbounded domains (`BUC(Ω̄)`), or explicitly scope/label the compact-domain version.

---

### 19. `OptimizationDynamics/Foundations/MeasureTheory/Integral/SignedRieszMarkov.lean` (`472ae25`)
**Literature Reference:** Rudin, *Real and Complex Analysis* (3rd ed., 1987), Theorem 6.19; Folland (1999), Theorems 7.2 & 7.17; Dunford & Schwartz, Vol. I, IV.6.3.
- **CRITICAL CITATION BUG:** All 3 `@[main_result]` theorems cite `brezis2011 "Theorem 4.10"`! **Verified directly:** Brezis (2011) **Theorem 4.10** states *"`L^p` is reflexive for any `p`, `1 < p < ∞`"* — NOT Riesz–Markov–Kakutani! (Brezis Ch. 4 covers $L^p$ spaces and $(L^p)^* \cong L^{p'}$, NOT Radon measures on $C(K)^*$.)

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `signed_riesz_markov_unique` (`:484`) | **EQUIVALENT** *(critical citation bug)* | Exact uniqueness of mutually singular regular finite Borel measures on arbitrary compact Hausdorff Borel spaces (no metrizability/separability). |
| `signed_riesz_markov_kakutani` (`:538`) | **EQUIVALENT** *(critical citation bug)* | Exact Jordan–Riesz–Kakutani representation on compact Hausdorff Borel spaces with `νp ⟂ₘ νm`, `Regular`, and `(νp univ + νm univ).toReal = ‖Λ‖`. Note: does not cover locally compact Hausdorff `C₀(X, ℝ)` or complex `C(K, ℂ)` (worth documenting or extending). |
| `pos_strongDual_riesz_measure` (`:707`) | **EQUIVALENT** *(critical citation bug)* | Exact unique regular finite Borel measure representing positive `Λ : StrongDual ℝ C(K, ℝ)` with `(μ univ).toReal = ‖Λ‖`. |

**Required Strengthening Action:**
Register `rudin1987` (or `folland1999`) in `docs/references.bib` and replace all bogus `@[cite brezis2011 "Theorem 4.10"]` attributes. (Mathematical statements on compact Hausdorff real `C(K, ℝ)` are authentic!)

---

### 20. `OptimizationDynamics/Foundations/Analysis/Normed/TraceClassAndSchatten.lean` (`b110109`)
**Literature Reference:** Gohberg & Krein (1969), *Introduction to the Theory of Linear Nonselfadjoint Operators*, Ch. II–III; Simon (2005), *Trace Ideals and Their Applications*, Ch. 1–3; Mirsky (1960).
- **Citation Note:** Cites `brezis2011 "Ch. 6"` — Brezis Ch. 6 does not cover Ky Fan norms, Schatten `p`-norms, Mirsky's theorem, or trace-class duality.

| Declaration (`file:line`) | Verdict | Exact Gap / Notes |
|---|---|---|
| `kyFanNorm_add_le` (`:307`) | **EQUIVALENT** | Exact Ky Fan `k`-norm subadditivity for arbitrary compact operators between complete Hilbert spaces over `[RCLike 𝕜]`. |
| `schattenNormENN_add_le` (`:629`) | **EQUIVALENT** | Exact Schatten `p`-norm triangle inequality for all `1 ≤ p < ∞` (note: `p = ∞` is operator norm). |
| `mirsky_eckart_young_schatten` (`:796`) | **EQUIVALENT** | Exact best rank-`≤ k` approximation in every Schatten-`p` quasinorm/norm (`0 < p < ∞`). |
| `opTrace_eq_tsum_basis` (`:974`) | **EQUIVALENT** | Exact basis independence of `Tr(T) = ∑' α, ⟪b α, T (b α)⟫` for any `HilbertBasis ι 𝕜 H` (even uncountable). |
| `opTrace_comp_comm` (`:1056`) | **EQUIVALENT** | Exact cyclicity `Tr(B T) = Tr(T B)` for any bounded `B` and trace-class `T`. |
| `traceNorm_eq_sup_dual` (`:1104`) | **EQUIVALENT** | Exact duality `‖T‖₁ = sup_{‖B‖ ≤ 1} ‖Tr(B T)‖`. |
| `norm_opTrace_comp_hs_le` (`:1190`) | **EQUIVALENT** | Exact `S, T ∈ 𝔖₂ ⇒ S T ∈ 𝔖₁` and `|Tr(S T)| ≤ ‖S‖₂ ‖T‖₂`. |

---

## Cross-Cutting Citation Bugs Discovered in Batch 1

1. **`SignedRieszMarkov.lean`**: `@[cite brezis2011 "Theorem 4.10"]` is **false** (Brezis Thm. 4.10 = reflexivity of `L^p`, `1 < p < ∞`). Needs `rudin1987` Thm. 6.19 / `folland1999` Thm. 7.17.
2. **`ReflectedBSDEComplete.lean` & `ReflectedBSDEExistence.lean`**: `@[cite elkaroui1987]` is **wrong paper** (El Karoui–Nguyen–Jeanblanc-Picqué 1987 ≠ El Karoui–Kapoudjian–Pardoux–Peng–Quenez 1997). Needs `elkaroui1997`.
3. **`DeGiorgiNashMoserComplete.lean`, `JohnNirenbergBMO.lean`, `CalderonZygmundLp.lean`**: cite `evans2010 "Section 6.3"` instead of `gilbargtrudinger2001` (Thms. 8.17, 8.20, 8.22, 9.9, Cor. 9.10) / `johnnirenberg1961` / `giaquinta1983` / `stein1970`.
4. **`KreinRutmanTheorem.lean`, `CompactSVDAndEckartYoung.lean`, `TraceClassAndSchatten.lean`**: cite `brezis2011 "Ch. 6"` for theorems not in Brezis Ch. 6 (Krein–Rutman, SVD, Eckart–Young, Ky Fan, Schatten, Mirsky, trace duality).
5. **`MultidimHomogenization.lean:2683`**: misplaced `@[main_result, cite bardi1997 ...]` on `private theorem hasFDerivAt_neg_hjNormSq_sub_smul` instead of `homogenization_rate_discounted` (`:2712`).
6. **`GrossHypercontractivity.lean`, `TalagrandKKLFriedgut.lean`**: cite `kallenberg2021 "Chapter 27"` — missing primary bibkeys (`gross1975`, `nelson1973`, `talagrand1994`, `kkl1988`, `friedgut1998`).


---

# Batch 2 Audit — Flagship Modules Across 5 Domains (36 Files)

> **Batch 2 Scope:** 36 flagship modules spanning Crandall–Ishii & HJB, Kružkov & Conservation Laws, Mean-Field Games & Master Equation, Stochastic & Differential Games, and PDE Control / SPDEs / Analysis.
> **Strictly read-only on all `.lean` and repo files.**

## Executive Summary Table (Batch 2)

| # | File | Verdict | Headline Issue / Strength |
|---|------|---------|--------------------------|
| 1 | `PDE/Viscosity/CrandallIshiiLemma.lean` | **LESS GENERAL (superseded)** | `C^{1,1}` special case only (superseded by #3); `supConv_*` & `volume_image_le_of_lipschitz` are `EQUIVALENT`. |
| 2 | `PDE/Viscosity/AlexandrovCrandallIshii.lean` | **EQUIVALENT** | Authentic CIL (1992) Thm. A.2 (Alexandrov), Lemma A.3 (Jensen), Thm. 3.2 (semiconvex/semiconcave). |
| 3 | `PDE/Viscosity/GeneralCrandallIshii.lean` | **EQUIVALENT** | Authentic bounded u.s.c./l.s.c. CIL (1992) Thm. 3.2 & Thm. 3.3 comparison on compact `K`. |
| 4 | `PDE/Viscosity/GeneralParabolicCrandallIshii.lean` | **EQUIVALENT** | Authentic bounded u.s.c./l.s.c. CIL (1992) Thm. 8.3 & Thm. 8.2 comparison on compact `K × [0, T]`. |
| 5 | `PDE/Viscosity/HJBDiffusionUniqueness.lean` | **EQUIVALENT** *(compact `K`)* | Unconditional controlled-diffusion HJB & lower/upper stochastic Isaacs comparison/uniqueness (zero `hCI`). |
| 6 | `PDE/ConservationLaws/KruzkovMonolithic.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `hG_cont`, global `|u| ≤ M`, `hint_t_α`, `hint_t_kato`; 1D only; mis-tagged `folklore`. |
| 7 | `PDE/ConservationLaws/KruzkovGlobalUniqueness.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | **Assumes `hkato`** + `hG_cont` + 4 integrability hypotheses; 1D only; tautology conjunct; mis-tagged `folklore`. |
| 8 | `PDE/ConservationLaws/KruzkovTheoremComplete.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | **Assumes BOTH `hkato` and `hflux_drop`**; `hslice_u`/`hslice_v` assumed; 1D only; mis-tagged `folklore`. |
| 9 | `PDE/ConservationLaws/GlimmInteraction.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Discrete front-list Lyapunov drop only (no Glimm random-choice scheme, BV compactness, or existence). |
| 10 | `PDE/ConservationLaws/PSystemEntropySolution.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Pointwise Rankine–Hugoniot / Lax jump / rarefaction identities only (no PDE solution existence). |
| 11 | `PDE/ConservationLaws/Euler1DEntropyAndShocks.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Pointwise algebraic Hugoniot / Second-Law / Lax jump identities only (no Euler entropy solution existence). |
| 12 | `Game/MeanField/CDLLMasterEndToEnd.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | End-to-end theorem is **LQ-only**; `masterProj_common_noise_residual_of_consistent` assumes solution. |
| 13 | `Game/MeanField/NonlinearMasterFBSDE.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Single instantiated `nonlinearMasterData` only; `nonlinear_decoupling_lasry_lions_mono` assumes `hdual`. |
| 14 | `Game/MeanField/McKeanVlasovMasterW2.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Deterministic ODEs (`HasDerivAt`, no Brownian motion); single-coupling bound (not `W₂` inf); algebraic `small_horizon_lip`. |
| 15 | `Game/MeanField/PotentialMFGAndCongestion.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Finite-state (`Fintype X`) uniqueness **assuming `hdual`**; 1D scalar `p ∈ ℝ` congestion examples. |
| 16 | `Game/MeanField/LQMFGAndApproxNash.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Static 1D scalar LQ-MFG; `n_player_eps_nash_bound` is a 1-line triangle inequality assuming `hopt, hsens1, hsens2`. |
| 17 | `Game/Stochastic/MertensNeymanEndToEnd.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `hshap` & `hvar`; does **NOT** prove Mertens–Neyman (1981) uniform value existence! Mis-tagged `folklore`. |
| 18 | `Game/Stochastic/MertensNeymanUniform.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Squeeze wrapper assuming `h1, h2, hlo_le_hi`; no Bewley–Kohlberg Puiseux theorem. (`vigeral` counterexample valid.) |
| 19 | `Game/Stochastic/MertensNeymanShapley.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `hcontr_l, hcontr_m, hshap, hlip, hstep_eps`; 2-state absorbing example only. |
| 20 | `Game/Differential/ElliottKaltonIsaacsEndToEnd.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes quadratic-error DPP inequalities `hl_sub, hl_sup, hu_sub, hu_sup` + continuity/growth of `V_low, V_up`. |
| 21 | `Game/Differential/ElliottKaltonDPP.lean` | **LESS GENERAL (partial)** | `upperVal_dpp_exact`/`lowerVal_dpp_exact` are `EQUIVALENT`; `*Value_isLocalSolutionOn_unconditional` still assume `hsub, hsup`! |
| 22 | `PDE/Parabolic/FursikovImanuvilovCarleman.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Pointwise algebraic commutator/coercivity identities only (no integral Carleman inequality or controllability). |
| 23 | `PDE/Parabolic/FursikovImanuvilovBoxEstimate.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Box-only (`boxSet a b`), assumes pre-computed derivative fields `wg, αgt, ψg, ψH, ΔΔα, Lsw, Rw, divSum`. |
| 24 | `OptimalControl/Stochastic/DaPratoZabczykEndToEnd.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `hmode_le`; HS semigroup Lipschitz bounds only (no SPDE existence). Wrong ref: `pazy1983` Ch. 1. |
| 25 | `OptimalControl/Stochastic/DaPratoZabczykComplete.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | **Assumes** stochastic convolution `Φ`, `hΦ_sum`, `hdiff_sum`, `hhs_lip`, `hst_cont`! Wrong ref: `pazy1983` Ch. 1. |
| 26 | `OptimalControl/SemilinearTorusSSC.lean` | **LESS GENERAL (partial)** | `H²(𝕋^d) ↪ ℓ¹ ↪ L^∞` (`d ≤ 3`) & `-Δ+c₀` isom are `EQUIVALENT`; SSC theorems wrap abstract Banach-space SSC. |
| 27 | `OptimalControl/StateConstrainedTorus.lean` | **EQUIVALENT** *(scoped to `𝕋^d`, `d ≤ 3`)* | Genuine Casas (1986) Thm. 4.1 KKT optimality on `𝕋^d` (`d ≤ 3`); note linear PDE & torus (not bounded `Ω` semilinear). |
| 28 | `OptimalControl/BangBangEllipticControl.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Abstract measure-theoretic growth lemma only (`casas_structural_growth`); not wired to an elliptic PDE control problem. |
| 29 | `Dynamics/OptimalTransport/OttoVillaniMeasureHWI.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | **Assumes** Brenier map `T/S`, `hma_logdet`, `hibp`, `hhwi`, `hlim`! |
| 30 | `PDE/Parabolic/KomuraGradientFlow.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `brezis_komura_uniform_limit` assumes `hcauchy`/`hlip`; does not construct `J_γ`/`u_γ` or prove `-u' ∈ A u`! (Helpers `EQUIVALENT`.) |
| 31 | `OptimalControl/InfDimLQRComplete.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Datko-type stability assuming `hcoerc`/`hcost` + scalar diagonal ARE; no infinite-dim operator Riccati `P` existence/synthesis. |
| 32 | `PDE/Elliptic/MorreySobolev.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes **`ContDiff ℝ 1 u`** instead of Sobolev **`W^{1,p}(ℝ^d)`** (missing density extension & bounded domains). |
| 33 | `PDE/Elliptic/GagliardoNirenbergSobolev.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes **`ContDiff ℝ 1 u` + `HasCompactSupport u`** instead of **`W^{1,p}(ℝ^d)`**; misses `d = 1`. (`loomis_whitney_lintegral` `EQUIVALENT`.) |
| 34 | `PDE/Elliptic/RellichKondrachovBox.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Compactness of diagonal multipliers on `ℓ²(ℕ^d)` only, **not** geometric `W^{1,p}(Ω) ↪↪ L^q(Ω)` on bounded `C¹` domains! |
| 35 | `Systems/ConverseLyapunov.lean` | **LESS GENERAL (partial)** | LaSalle invariance (`omegaLimit_*`) is `EQUIVALENT`; `converseLyap_*` miss `C¹` smoothness of `V` (only `HasDerivAt` along orbit & Lip). |
| 36 | `Systems/SontagISSSmallGain.lean` | **LESS GENERAL (partial)** | Linear-rate exponential ISS-Lyapunov & passivity valid; misses general `𝒦_∞` ISS-Lyapunov (`-α₃(‖x‖)`) and general nonlinear small-gain. |

**Batch 2 Tally (36 files): 5 EQUIVALENT · 0 MORE GENERAL · 31 LESS GENERAL / INCOMPLETE (4 partial with solid cores, 27 rejected as incomplete/restricted/proxy-heavy).**

---

## Detailed Notes on High-Priority Batch 2 Findings

### A. Crandall–Ishii & HJB Uniqueness (STRONGEST CLUSTER — 4/5 `EQUIVALENT`!)
- **`AlexandrovCrandallIshii.lean` (`EQUIVALENT`):** Genuine proof of Alexandrov's twice-differentiability theorem (`alexandrov_twice_diff_ae`, `:845`), semiconvexity extension (`:887`), null-set-avoiding Jensen lemma (`:949`, `:1376`), and semiconvex/semiconcave Crandall–Ishii lemma (`:1502`).
- **`GeneralCrandallIshii.lean` (`EQUIVALENT`):** Genuine bounded u.s.c./l.s.c. Crandall–Ishii theorem (`crandall_ishii_theorem_general`, `:574`, CIL 1992 Thm. 3.2) and comparison principle (`second_order_comparison_no_hCI_usc`, `:864`, CIL Thm. 3.3 on compact `K`). Minor note: global `|u| ≤ M` on `ℝ^n` in `crandall_ishii_theorem_general` (standard localization extends from `K` in `second_order_comparison_no_hCI_usc`).
- **`GeneralParabolicCrandallIshii.lean` (`EQUIVALENT`):** Genuine bounded u.s.c./l.s.c. parabolic Crandall–Ishii theorem (`parabolic_crandall_ishii_general`, `:313`, CIL Thm. 8.3) and parabolic comparison (`parabolic_comparison_no_hCI_usc`, `:428`, CIL Thm. 8.2 on compact `K × [0, T]`).
- **`HJBDiffusionUniqueness.lean` (`EQUIVALENT`, compact `K`):** Unconditional comparison & uniqueness for controlled-diffusion HJB (`:549`, `:583`) and lower/upper stochastic Isaacs PDEs (`:735`, `:809`, `:882`) on compact `K` — zero `hCI` proxy!
- **`CrandallIshiiLemma.lean` (`LESS GENERAL`, superseded):** `crandall_ishii_lemma_c11` (`:827`) and `second_order_comparison_no_hCI` (`:1480`) assume `C^{1,1}` (`HasFDerivAt` + `LipschitzWith` gradient). Fully superseded by `GeneralCrandallIshii.lean`; keep clearly labeled as `C^{1,1}` stepping stone.

### B. Kružkov & Conservation Laws (CRITICAL REJECTIONS — 0/6 `EQUIVALENT`)
- **`KruzkovMonolithic.lean` (`:855`):** Assumes `hG_cont` (time-continuity of `L¹` distance instead of deriving from `C([0, T]; L¹_loc)` entropy solutions!), pointwise global `∀ t x, |u t x| ≤ M` (`Measurable`, not `L^∞`), and explicit `hint_t_α`, `hint_t_kato`. **1D only** (missing `d`-D Kružkov 1970!). Mis-tagged `@[main_result, folklore]`!
- **`KruzkovGlobalUniqueness.lean` (`:232`):** Literally **assumes `hkato`** (the Kato entropy inequality!) plus `hG_cont`, `hint_x`, `hint_β`, `hint_kato`, `hint_t_α`, `hint_t_kato`, and contains a vacuous conjunct `(u t₁ =ᵐ v t₁ → True)`.
- **`KruzkovTheoremComplete.lean` (`:637`):** Literally **assumes BOTH `hkato` and `hflux_drop`**! `kruzkov_doubled_mollified_complete` (`:263`) assumes `hslice_u` and `hslice_v`.
- **`GlimmInteraction.lean` (`:923`, `:1001`):** Only proves the discrete list-level Glimm quadratic interaction functional drop (`GlimmChain`), NOT the Glimm (1965) random-choice existence theorem for hyperbolic systems!
- **`PSystemEntropySolution.lean` & `Euler1DEntropyAndShocks.lean`:** Only pointwise algebraic Rankine–Hugoniot, Lax shock, entropy dissipation, and rarefaction identities — no PDE weak/entropy solution existence.
- **Action:** Build genuine `d`-D Kružkov (1970) Theorem 1 (`L¹_loc` contraction & uniqueness from `IsKruzkovEntropySolution` + `L^∞` + `L¹`-continuity only, zero `hkato`/`hflux_drop`/`hint_*`), and register `kruzkov1970` in `docs/references.bib` (remove `folklore`!).

### C. Mean-Field Games & Master Equation (CRITICAL REJECTIONS — 0/5 `EQUIVALENT`)
- **`CDLLMasterEndToEnd.lean`:** `cdll_lq_common_noise_end_to_end` (`:364`) is **LQ-only** (`H(p) = ½‖p‖²`, `F = 0`, quadratic `G`); `masterProj_common_noise_residual_of_consistent` (`:132`) assumes `IsConsistentMasterEquationSolution`!
- **`NonlinearMasterFBSDE.lean`:** Only solves one specific instantiated `nonlinearMasterData m d T` (`:217`), not a general class of nonlinear master equations; `nonlinear_decoupling_lasry_lions_mono` (`:246`) assumes `hdual`!
- **`McKeanVlasovMasterW2.lean`:** `fbsde_duality_identity_uncond` (`:220`) & `fbsde_lasry_lions_uncond` (`:257`) are **deterministic ODEs** (zero Brownian motion!); `convKernel_lip_w2` (`:88`) uses an arbitrary coupling `π` (not `W₂`); `fbsde_small_horizon_lip` (`:298`) is pure algebra from assumed `h_fwd, h_bwd`.
- **`PotentialMFGAndCongestion.lean`:** Finite-state (`Fintype X`) uniqueness **assuming `hdual`** (`:134`, `:166`); `potential_mfg_congestion_unique` & `antimonotone_mfg_three_equilibria` are 1D scalar examples.
- **`LQMFGAndApproxNash.lean`:** Static 1D scalar (`a b q r γ x₀ m : ℝ`) LQ-MFG; `n_player_eps_nash_bound` (`:284`) assumes `hopt, hsens1, hsens2`.

### D. Stochastic & Differential Games (CRITICAL REJECTIONS — 0/5 `EQUIVALENT`)
- **`MertensNeymanEndToEnd.lean` (`:336`):** Assumes Shapley Bellman inequality `hshap` AND step-variation `hvar`; does **NOT** prove Mertens–Neyman (1981) uniform value existence for finite two-player zero-sum stochastic games! Mis-tagged `folklore`!
- **`MertensNeymanUniform.lean` (`:188`):** `mertens_neyman_uniform_value` is a squeeze lemma assuming `h1, h2, hlo_le_hi`; no Bewley–Kohlberg (1976) Puiseux expansion theorem is formalized!
- **`MertensNeymanShapley.lean`:** Assumes `hcontr_l, hcontr_m, hshap, hlip, hstep_eps`; concrete example is a single 2-state absorbing game.
- **`ElliottKaltonIsaacsEndToEnd.lean` (`:239`):** `evans_souganidis_value_eq` **assumes** the quadratic-error DPP inequalities `hl_sub, hl_sup, hu_sub, hu_sup` and continuity/linear growth of `V_low, V_up`!
- **`ElliottKaltonDPP.lean`:** `upperVal_dpp_exact` (`:279`) & `lowerVal_dpp_exact` (`:446`) are **EQUIVALENT** causal-flow DPPs, **but** `*Value_isLocalSolutionOn_unconditional` (`:538`, `:558`) still assume `hsub, hsup` instead of deriving them from the exact DPP and ODE dynamics!

### E. PDE Control, SPDEs & Analysis (1/15 `EQUIVALENT`)
- **`StateConstrainedTorus.lean` (`EQUIVALENT`, scoped to `𝕋^d`, `d ≤ 3`):** Genuine Casas (1986) Thm. 4.1 KKT optimality on `𝕋^d` (`d ≤ 3`). *(Note: `c49a074` upgrades the multiplier `μ` to a genuine unique regular finite Borel Radon measure.)*
- **`FursikovImanuvilovCarleman.lean` & `FursikovImanuvilovBoxEstimate.lean` (REJECTED):** Pointwise algebraic commutator identities and box-only estimate taking pre-computed derivative fields `wg, αgt, ψg, ψH, ΔΔα, Lsw, Rw, divSum` as hypotheses (missing actual PDE `w = e^{sα} y` derivation and general smooth bounded `Ω`!).
- **`DaPratoZabczykEndToEnd.lean` & `DaPratoZabczykComplete.lean` (REJECTED):** `dpz_mult_mild_of_hs_ito` (`:250`) assumes `Φ`, `hΦ_sum`, `hdiff_sum`, `hhs_lip`, `hst_cont` instead of constructing the stochastic convolution from `(S, B, X)`. `hs_ito_parseval_lip_bound` assumes `hmode_le`. **Wrong citation:** `pazy1983` Ch. 1 (needs `dapratozabczyk1992` Ch. 7).
- **`OttoVillaniMeasureHWI.lean` (REJECTED):** `measure_otto_villani_hwi` (`:254`) and `measure_talagrand_t2` (`:351`) **assume** the Brenier transport map `T`/`S`, Monge–Ampère log-determinant inequality `hma_logdet`, and integration-by-parts `hibp`! `measure_gross_lsi` assumes `hhwi`; `measure_poincare_of_lsi_quad` assumes `hlim`.
- **`KomuraGradientFlow.lean` (REJECTED):** `brezis_komura_uniform_limit` (`:275`) assumes `hcauchy` and `hlip`; does not construct `J_γ` (Minty's theorem), solve the Yosida ODE `u_γ`, or prove the limit satisfies `-u'(t) ∈ A(u(t))` a.e.!
- **`InfDimLQRComplete.lean` (REJECTED):** Valid Datko-type stability assuming `hcoerc`/`hcost` + scalar diagonal ARE; missing infinite-dimensional operator Riccati equation existence/uniqueness & feedback synthesis.
- **`MorreySobolev.lean` (`:237, :428, :494`) & `GagliardoNirenbergSobolev.lean` (`:490, :576, :690`) (REJECTED):** Assume **`ContDiff ℝ 1 u`** (and `HasCompactSupport u` for GNS) instead of Sobolev **`W^{1,p}(ℝ^d)`**! Missing density extension to weak derivatives (and `d = 1` for GNS). `loomis_whitney_lintegral` (`:381`) is **EQUIVALENT**.
- **`RellichKondrachovBox.lean` (REJECTED):** Proves compactness of diagonal sequence multipliers on `ℓ²(ℕ^d)` only, not geometric Rellich–Kondrachov `W^{1,p}(Ω) ↪↪ L^q(Ω)` for bounded `C¹` domains `Ω ⊆ ℝ^d`.
- **`BangBangEllipticControl.lean` (REJECTED):** `casas_structural_growth` (`:168`) is an abstract measure-theoretic lemma, not wired to an elliptic PDE optimal control problem.
- **`SemilinearTorusSSC.lean` (partial):** `H²(𝕋^d) ↪ ℓ¹ ↪ L^∞` (`d ≤ 3`) and `-Δ + c₀` isomorphism are **EQUIVALENT**; SSC theorems wrap abstract Banach-space SSC (`casasm1986` is wrong key for Casas–Tröltzsch SSC).
- **`ConverseLyapunov.lean` (partial):** LaSalle invariance (`omegaLimit_*`) is **EQUIVALENT**; `converseLyap_*` lack `C¹` regularity of `V` (required by Khalil Thm. 4.14).
- **`SontagISSSmallGain.lean` (partial):** Exponential ISS-Lyapunov & passivity valid; misses general `𝒦_∞` ISS-Lyapunov and general nonlinear small-gain.


---

# Batch 3 Audit — Remaining Flagship Modules (50 Files)

> **Batch 3 Scope:** `StateConstrainedTorusMeasure.lean` (`c49a074`) + 49 remaining modules across PDE Control, Stochastic Calculus, Probability, Optimal Transport, Viscosity/Elliptic PDE, Foundations, LDP, and Brownian Motion.
> **Strictly read-only on all `.lean` and repo files.**

## Executive Summary Table (Batch 3)

| # | File | Verdict | Headline Issue / Strength |
|---|------|---------|--------------------------|
| 1 | `OptimalControl/StateConstrainedTorusMeasure.lean` (`c49a074`) | **EQUIVALENT** *(scoped `𝕋^d`, `d ≤ 3`)* | Genuine unique regular finite nonnegative Borel Radon multiplier measure `μ` with active-set support `μ {S uBar < ψ} = 0` & `(μ univ).toReal = ‖Λ‖` (fix any `brezis2011` Thm. 4.10 prose ref). |
| 2 | `OptimalControl/SemilinearTorusCubic.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Proves Fréchet deriv of `y ↦ y³` in `H²(𝕋^d) → L²(𝕋^d)` (`d ≤ 3`) & implicit-function deriv assuming `L_isom`, `hpde`, `hS_lip`; no PDE existence proved. |
| 3 | `OptimalControl/SemilinearTorusAdjoint.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `L_isom`, `hpde`, `hS_lip` (no existence/uniqueness of semilinear cubic PDE on `𝕋^d`). |
| 4 | `OptimalControl/StateConstrainedElliptic.lean` | **EQUIVALENT** *(abstract Hilbert Casas Thm. 4.1)* | Abstract `S : U →L C(K, ℝ)` KKT multiplier `μ : StrongDual ℝ C(K, ℝ)` under Slater; upgraded to Borel measure in #1. |
| 5 | `OptimalControl/NavierStokesControl.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `IsNSEvolutionCurve`, `IsNSAdjointCurve`, `hvi`, `hadj_small`; does not construct NS state or adjoint solutions. |
| 6 | `OptimalControl/Stochastic/NovikovLocalization.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Stopping-time localization & bounded-drift Girsanov helpers; does not prove full Novikov criterion from `𝔼[exp(½⟨M⟩_T)] < ∞` alone. |
| 7 | `OptimalControl/Stochastic/FreidlinWentzellLDP.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Individual building blocks (CM energy compactness, Mills ratio, contraction principle, gradient quasipotential); no full SDE Freidlin–Wentzell LDP! |
| 8 | `OptimalControl/Stochastic/FeynmanKacFormula.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Explicit OU and harmonic-oscillator PDE checks only — no general Feynman–Kac probabilistic representation theorem! |
| 9 | `OptimalControl/Stochastic/WienerClarkOcone.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `clark_ocone_of_malliavin_duality` (`:259`) **assumes `hdual`** (the entire Malliavin–Clark–Ocone duality!); `malliavin_Wt1_Wt_exact` is algebraic. |
| 10 | `Probability/SteinLemma24Complete.lean` | **LESS GENERAL (partial)** | `steinSol_deriv_lipschitz_uncond` (`:361`) is **EQUIVALENT** (CGS Lemma 2.4)! **BUT** `stein_wasserstein1_complete` (`:410`) **assumes `h_loo`** (leave-one-out Stein identity)! |
| 11 | `Probability/SteinWassersteinUncond.lean` | **LESS GENERAL (partial)** | `steinSol_deriv_abs_le_four` (`:417`) is **EQUIVALENT** (`|f_h'| ≤ 4`)! **BUT** `stein_wasserstein1_of_deriv_lip` (`:566`) **assumes `h_loo` and `hf'_lip`**! |
| 12 | `Probability/LevyKhintchineUnique.lean` | **EQUIVALENT** | Full uniqueness of Lévy–Khintchine triplet `(b, σ², ν)` (`lkTriplet_unique`, `:358`). |
| 13 | `Probability/SkorokhodReflection.lean` | **EQUIVALENT** | Full 1D Skorokhod existence, uniqueness, 1-Lip regulator, 2-Lip reflection, sharp constant 2, 2D Harrison–Reiman contraction. |
| 14 | `OptimalControl/Stochastic/EthierKurtzTrotterKato.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `ethierKurtz_via_trotterKato` (`:276`) **assumes `hduh` (Duhamel), `hR_comm`, `hRT_comm`, `hduh_cont`, `hdense`, `hR_inv`, `hR_dense`, `hS_eq`, `hsemi`**! |
| 15 | `PDE/Elliptic/PoincareWirtingerBox.lean` | **EQUIVALENT** *(1D/box `C¹`)* | Exact Friedrichs `L²` & Poincaré–Wirtinger 1D/box (`d`-D boxes). Note: regular functions on boxes, not general `W^{1,p}` domains. |
| 16 | `PDE/Elliptic/PoincareWirtingerInd.lean` | **EQUIVALENT** *(box `C¹`)* | Exact `L^p` Friedrichs & `d`-D box `L²` Poincaré–Wirtinger (`poincare_wirtinger_box_l2`, `:290`). |
| 17 | `Dynamics/OptimalTransport/JKOEntropyEulerLagrange.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes `hd_pot`, `hd_ent`, `hmin` (no JKO minimizer existence, no `τ → 0` Fokker–Planck limit); `jko_fokker_planck_global_rate` assumes `hstep` & `haction`. |
| 18 | `Nonconvex/NonsmoothTiltStability.lean` | **EQUIVALENT** *(Hilbert-space tilt)* | Clean Fréchet/limiting second-order subdiff, coderivative coercivity, and Moreau-envelope tilt stability. |
| 19 | `VI/HemivariationalInequality.lean` | **EQUIVALENT** *(abstract Hilbert HVI)* | Clarke inclusion, uniqueness, Lipschitz dependence, perturbation existence/uniqueness under `α > m_j`. |
| 20 | `VI/DGapAndGeneralizedMono.lean` | **EQUIVALENT** *(abstract D-gap)* | Regularized gap, Fukushima descent, D-gap sandwich/zero-iff/error bound, generalized monotonicity hierarchy. |
| 21 | `Game/Differential/IsaacsPursuitEvasion.lean` | **EQUIVALENT** *(geometric identities)* | Simple-motion survival guarantee, Apollonius circle, farthest escape point, Lady-in-the-Lake `γ < π + 1`. |
| 22 | `PDE/Viscosity/ABPMaximumPrinciple.lean` | **EQUIVALENT** *(classical `C²`)* | Authentic Aleksandrov–Bakelman–Pucci elliptic maximum principle (`abp_maximum_principle`, `:582`) for `C²` solutions on bounded open `Ω`. |
| 23 | `PDE/Viscosity/ABPCaffarelliBarrier.lean` | **EQUIVALENT** *(classical `C²`)* | Pucci barrier, ABP with drift, Caffarelli–Cabré growth lemma (`caffarelli_cabre_growth_lemma`, `:795`) for `C²`. |
| 24 | `PDE/Viscosity/KrylovSafonovComplete.lean` | **LESS GENERAL (partial — `C²` only)** | Genuine Krylov–Safonov weak Harnack & Hölder (`:1230`, `:1600`) for measurable `A`, **but** requires **`C²`** (not viscosity / `W^{2,n}` strong solutions!). |
| 25 | `PDE/Viscosity/KrylovSafonovFullHarnack.lean` | **LESS GENERAL (partial — `C²` only)** | Genuine full Harnack, pointwise `C^{0,α}`, sub-`C^{0,α}` Liouville (`:488`, `:1344`, `:1620`), **but** requires **`C²`** (not viscosity / `W^{2,n}`)! |
| 26 | `PDE/Viscosity/ParabolicABPKrylovTso.lean` | **EQUIVALENT** *(classical `C^{2,1}`)* | Authentic Krylov–Tso parabolic ABP maximum principle (`:896`, `:989`, `:1098`, `:1142`) on bounded `Ω × [0, T]`. |
| 27 | `PDE/Elliptic/DeGiorgiMoserIteration.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Predecessor of `DeGiorgiNashMoserComplete`: **`ContDiff ℝ 1 u`**, `d ≥ 3`, global `A`, `p₀ ≥ 2` only. |
| 28 | `PDE/Elliptic/MoserHarnack.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Predecessor of `DeGiorgiNashMoserComplete`: **`ContDiff ℝ 1 u`**, `d ≥ 3`, global `A`, explicit `hbmo` assumption. |
| 29 | `PDE/Elliptic/NirenbergH2Regularity.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Assumes **`ContDiff ℝ 2 u`** (and `HasCompactSupport u` globally) instead of weak `H¹_loc` solutions proving `u ∈ H²_loc`! |
| 30 | `PDE/Elliptic/HardyNashInterpolation.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Hardy `L^p`, Nash (`d = 1, 2, ≥ 3`), Gagliardo–Nirenberg interp all assume **`ContDiff ℝ 1 u`** (and `hvan` near 0 for `ℝ^d` Hardy), missing `W^{1,p}` density! |
| 31 | `Foundations/Analysis/Normed/RieszSchauderFredholm.lean` | **EQUIVALENT** | Complete Banach-space Riesz–Schauder–Fredholm theory (Schauder dual compactness, Fredholm alternative, `finrank ker = finrank ker*`, discrete countable spectrum). |
| 32 | `Foundations/MeasureTheory/Integral/BrezisLiebAndYoung.lean` | **EQUIVALENT** | Brezis–Lieb lemma, Radon–Riesz `L^p`, Minkowski integral inequality in full generality. |
| 33 | `Foundations/MeasureTheory/Integral/HardyLittlewoodAndMarcinkiewicz.lean` | **EQUIVALENT** | Layer cake, Marcinkiewicz interpolation (`p₁ < ∞` & `p₁ = ∞`), Vitali 3r covering, Hardy–Littlewood maximal weak `(1,1)` & strong `L^p`. |
| 34 | `Foundations/MeasureTheory/Integral/RieszThorinInterpolation.lean` | **EQUIVALENT** *(note on simple fns)* | Hadamard 3-lines, Riesz–Thorin on simple functions, Hausdorff–Young on finite abelian groups. |
| 35 | `Foundations/MeasureTheory/Integral/CalderonZygmundOperator.lean` | **EQUIVALENT** | `d`-D Calderón–Zygmund decomposition, weak `(1,1)` & strong `L^p` for Hörmander singular integrals, Lipschitz kernel criterion. |
| 36 | `Foundations/MeasureTheory/Integral/PrekopaLeindlerAndBrunnMinkowski.lean` | **EQUIVALENT** | Prékopa–Leindler, Brunn–Minkowski (mul & add), Minkowski content isoperimetric inequality, marginal log-concavity on finite-dim Haar spaces. |
| 37 | `Foundations/MeasureTheory/Integral/ContinuousHausdorffYoung.lean` | **LESS GENERAL (partial)** | `hausdorff_young_of_integrable` & `fourier_plancherel_eq` are `EQUIVALENT` (on `L¹ ∩ L^p`); `heisenberg_uncertainty_innerProduct` (`:611`) is **Schwartz-only** `𝓢` (missing `H¹ ∩ x⁻¹ L²`). |
| 38 | `Foundations/MeasureTheory/Integral/BorellBrascampLieb.lean` | **EQUIVALENT** | Full Borell–Brascamp–Lieb inequality on finite-dim Haar spaces, PL/BM corollaries, marginal `p`-concavity! |
| 39 | `Probability/DonskerVaradhanAndMarton.lean` | **EQUIVALENT** | Donsker–Varadhan variational formula, Pinsker, Bobkov–Götze equivalence, KL superadditivity on product spaces. |
| 40 | `Probability/EntropyTensorizationAndHerbst.lean` | **EQUIVALENT** | KL/`f`-div data processing, Efron–Stein, entropy subadditivity, LSI tensorization, McDiarmid, Herbst argument! |
| 41 | `Probability/GrossGaussianLSI.lean` | **LESS GENERAL (partial)** | `hypercube_gross_lsi` (`:238`), `gaussian_concentration_tail`, `gaussian_talagrand_t1`, `gaussian_poincare_pi` are solid; `gaussian_gross_lsi_1d`/`_pi` assume **`C²` positive bounded `f, f', f''`** (missing `H¹(γ_d)` density extension!). |
| 42 | `Probability/LargeDeviationsCramer.lean` | **EQUIVALENT** | Cramér upper & Esscher lower bounds + exact Gaussian/Bernoulli/Exponential rate functions. |
| 43 | `Probability/SanovAndCramerPi.lean` | **EQUIVALENT** | Finite-alphabet Sanov upper bound, product MGF/Esscher identities, exact multinomial-KL bounds. |
| 44 | `Probability/VaradhanAndSanovLimits.lean` | **EQUIVALENT** | Finite-alphabet Sanov limsup/liminf LDP, Gärtner–Ellis compact upper bound, Varadhan integral lemma, Donsker–Varadhan Gibbs formula. |
| 45 | `OptimalControl/Stochastic/TanakaLocalTime.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | **No Brownian motion `W_t`!** `tanaka_formula_exact` (`:287`) is a 1-line algebraic rearrangement of `tanakaLocalTime`! (Mollifier/first-moment helpers valid.) |
| 46 | `OptimalControl/Stochastic/TanakaOccupationTime.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Mollified occupation-time convergence for deterministic continuous `w`; `tanaka_posPart_exact` & `meyer_tanaka_piecewise_linear` are algebraic rearrangements (no Brownian motion!). |
| 47 | `OptimalControl/Stochastic/BesselPolarity.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Proves harmonicity of `log|x|`, `|x|^{2-d}` and scalar annulus limits only — **no Brownian motion polarity/recurrence/transience proof**! |
| 48 | `Probability/BrownianReflectionAndLIL.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | PDF/CDF calculus identities (max/hit/arcsine) + abstract Borel–Cantelli LIL upper bound assuming `hmax`; no Brownian reflection principle or lower LIL! |
| 49 | `Probability/BrownianHittingLaplace.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Inverse-Gaussian Laplace transform calculus + abstract continuous LIL upper bound assuming `hmax` (no Brownian motion hitting-time proof or lower LIL!). |
| 50 | `OptimalControl/ModicaMortolaND.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | `Γ`-liminf/limsup **only for planar jump `planarJumpND` and `C¹` functions** (missing general finite-perimeter sets `BV` / `L¹(Ω)` `Γ`-convergence!). Mis-tagged `folklore`. |

**Batch 3 Tally (50 files): 26 EQUIVALENT · 0 MORE GENERAL · 24 LESS GENERAL / INCOMPLETE (5 partial with strong cores, 19 rejected).**

---

## Grand Cumulative Tally — Batches 1 + 2 + 3 (106 Files Audited!)

| Verdict | Batch 1 (20) | Batch 2 (36) | Batch 3 (50) | **Total (106)** |
|---------|--------------|--------------|--------------|-----------------|
| **EQUIVALENT** *(incl. verified scoped/citation-bug items)* | 7 | 5 | 26 | **38** |
| **MORE GENERAL (missing classical corollary)** | 1 | 0 | 0 | **1** |
| **LESS GENERAL / INCOMPLETE** *(partial + rejected)* | 12 | 31 | 24 | **67** |

### Top Priority Citation Fixes Flagged Across All 3 Batches
1. `SignedRieszMarkov.lean`: `@[cite brezis2011 "Theorem 4.10"]` is **false** (Brezis Thm. 4.10 = `L^p` reflexivity, NOT Riesz–Markov–Kakutani). *(Being fixed by `@birkhoff` per `#692`.)*
2. `ReflectedBSDEComplete.lean` & `ReflectedBSDEExistence.lean`: `@[cite elkaroui1987]` is the **wrong paper** (needs `elkaroui1997`). *(Being fixed by `@bsde-fixer` per `#690`.)*
3. `MultidimHomogenization.lean:2683`: misplaced `@[main_result]` on `private theorem hasFDerivAt_neg_hjNormSq_sub_smul` (should be on `homogenization_rate_discounted` at `:2712`).
4. `DeGiorgiNashMoserComplete.lean`, `JohnNirenbergBMO.lean`, `CalderonZygmundLp.lean`: cite `evans2010 §6.3` instead of `gilbargtrudinger2001` / `johnnirenberg1961` / `giaquinta1983` / `stein1970`.
5. `DaPratoZabczykComplete.lean`, `DaPratoZabczykEndToEnd.lean`: cite `pazy1983` Ch. 1 instead of `dapratozabczyk1992` Ch. 7.
6. `KreinRutmanTheorem.lean`, `CompactSVDAndEckartYoung.lean`, `TraceClassAndSchatten.lean`: cite `brezis2011` Ch. 6 for theorems outside Brezis Ch. 6.
7. `KruzkovMonolithic.lean`, `KruzkovGlobalUniqueness.lean`, `KruzkovTheoremComplete.lean`, `MertensNeymanEndToEnd.lean`, `ModicaMortolaND.lean`: classic landmark theorems mis-tagged `folklore`!


---

# Batch 4 Audit — Remaining `347ff15..d58af06` Modules (16 Files)

> **Batch 4 Scope:** 16 remaining files completing 100% coverage of `347ff15..HEAD` (122 files total across Batches 1–4).
> **Strictly read-only on all `.lean` and repo files.**

## Executive Summary Table (Batch 4)

| # | File | Verdict | Headline Issue / Strength |
|---|------|---------|--------------------------|
| 1 | `PDE/Hyperbolic/WaveObservabilityBox.lean` | **LESS GENERAL (superseded)** | `wave_observability_box` (`:237`) assumes `hmorawetz, hE_cons, hX0, hXT`; superseded by #2. |
| 2 | `PDE/Hyperbolic/WaveObservabilityComplete.lean` | **EQUIVALENT** *(scoped: `C²` on `d`-D box)* | Unconditional Komornik–Zuazua boundary observability inequality for Dirichlet wave equation (`:105`). |
| 3 | `PDE/Elliptic/KornInequality.lean` | **EQUIVALENT** *(scoped: `C²` on `d`-D box)* | Sharp constant `2` Korn's first inequality (`:300`) & Navier–Lamé coercivity (`:328`); note `C²` on boxes (missing `H₀¹(Ω)` density). |
| 4 | `PDE/Hyperbolic/SchrodingerObservabilityBox.lean` | **LESS GENERAL (superseded)** | `schrodinger_observability_box` (`:381`) assumes `hmorawetz, hE_cons, hX0, hXT`; superseded by #5. |
| 5 | `PDE/Hyperbolic/SchrodingerObservabilityComplete.lean` | **EQUIVALENT** *(scoped: `C²` on `d`-D box)* | Unconditional Morawetz boundary observability inequality for Dirichlet Schrödinger equation (`:82`). |
| 6 | `PDE/Hyperbolic/NLSGlasseyVirial.lean` | **LESS GENERAL (superseded)** | Pointwise algebraic virial identities + abstract parabola blowup lemmas; superseded by #8. |
| 7 | `PDE/Hyperbolic/NLSGlasseyComplete.lean` | **LESS GENERAL (superseded)** | Helper lemmas + box blowup wrapper; superseded by #8. |
| 8 | `PDE/Hyperbolic/NLSGlasseyBoxTheorem.lean` | **EQUIVALENT** *(scoped: `C²` on `d`-D box)* | Unconditional Glassey (1977) finite-time blowup for `C²` focusing NLS with Dirichlet BC on boxes (`:116`). *(Classical version is on `ℝ^d` with finite variance `∫ |x|² |u|² < ∞`.)* |
| 9 | `PDE/ConservationLaws/PSystemRiemann.lean` | **EQUIVALENT** | Complete 1D p-system Riemann solver (`∃! p` under non-vacuum condition, `:399+`). |
| 10 | `PDE/ConservationLaws/ShallowWaterRiemann.lean` | **EQUIVALENT** | Complete 1D Saint-Venant Riemann solver, Stoker dam-break (`:388`), strict hydraulic-jump energy dissipation (`:494`). |
| 11 | `PDE/ConservationLaws/Euler1DRiemann.lean` | **EQUIVALENT** | Complete 1D compressible Euler Riemann solver (`:399`), strict hyperbolicity, `C¹` wave matching, shock-tube bracket (`:447`). |
| 12 | `PDE/Parabolic/ProdiSerrin3DNS.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Vector-calc identities (`div curl = 0`, Lamb identity) + scalar Grönwall/Young exponent algebra; does **not** prove BKM (1984) or Prodi–Serrin (1959/1962) 3D NS regularity! |
| 13 | `PDE/Parabolic/Euler3DHelicityAndVorticity.lean` | **LESS GENERAL / INCOMPLETE (REJECTED)** | Pointwise 3D vorticity/helicity identities + exact Beltrami ABC NS solution (`:341`); does **not** prove integral helicity conservation `dℋ/dt = 0` for 3D Euler on `ℝ³`/`𝕋³`! |
| 14 | `PDE/Parabolic/PorousMediumBarenblatt.lean` | **EQUIVALENT** | Exact Barenblatt–Pattle self-similar PME solution (`:469`), Darcy pressure PDE (`:393`), Darcy flux, free-boundary speed, and mass conservation (`:645`) on arbitrary finite-dim inner product spaces! |
| 15 | `PDE/Viscosity/KrylovSafonovRegularity.lean` | **LESS GENERAL (helpers)** | Abstract weak-`L^ε` power decay & oscillation decay lemmas assuming `hstep` / `hshrink` (building blocks for `KrylovSafonovComplete`). |
| 16 | `PDE/Viscosity/KrylovSafonovHarnackE2E.lean` | **LESS GENERAL (building blocks)** | `C²` only + assumes `hcube` (`:446`), `hwh_lo`/`hwh_hi` (`:555`), `hshrink` (`:669`); superseded by `KrylovSafonovFullHarnack`. |

**Batch 4 Tally (16 files): 8 EQUIVALENT · 0 MORE GENERAL · 8 LESS GENERAL / INCOMPLETE.**

---

## Corrected Grand Cumulative Tally — Batches 1–4 (122 Files = 100% of Target Scope)

| Verdict | Batch 1 (20) | Batch 2 (36) | Batch 3 (50) | Batch 4 (16) | **Total (122)** |
|---------|--------------|--------------|--------------|--------------|-----------------|
| **EQUIVALENT** *(incl. scoped/citation-bug items)* | 7 | 5 | 25 | 8 | **45** |
| **MORE GENERAL (missing classical corollary)** | 1 | 0 | 0 | 0 | **1** |
| **LESS GENERAL / INCOMPLETE** *(partial + superseded + rejected)* | 12 | 31 | 25 | 8 | **76** |

> *Correction note on Batch 3 tally:* Batch 3 row count was double-checked programmatically: **25 `EQUIVALENT`** + **25 `LESS GENERAL / INCOMPLETE`** = **50** (correcting the earlier prose typo "26 / 24").

---

## Missing / False BibTeX Keys Table (For Integration Commit #8)

| File(s) Affected | Current Bad / Imprecise Citation | Actual Literature Source | Required `docs/references.bib` Action |
|---|---|---|---|
| `SignedRieszMarkov.lean` *(and check `StateConstrainedTorusMeasure.lean`)* | `@[cite brezis2011 "Theorem 4.10"]` (**FALSE**: Brezis Thm. 4.10 is `L^p` reflexivity, `1 < p < ∞`!) | Rudin, *Real and Complex Analysis* (3rd ed., 1987), Thm. 6.19; or Folland (1999), Thms. 7.2 & 7.17 | Add `rudin1987` and/or `folland1999`; fix `@[cite]` keys. |
| `ReflectedBSDEComplete.lean`, `ReflectedBSDEExistence.lean` | `@[cite elkaroui1987]` (**WRONG PAPER**: El Karoui–Nguyen–Jeanblanc-Picqué 1987, degenerate diffusion control!) | El Karoui, Kapoudjian, Pardoux, Peng & Quenez (1997), *Ann. Probab.* 25(2):702–737 | Add `elkaroui1997`; replace every `elkaroui1987`. |
| `DeGiorgiNashMoserComplete.lean`, `JohnNirenbergBMO.lean`, `CalderonZygmundLp.lean`, `DeGiorgiMoserIteration.lean`, `MoserHarnack.lean` | `@[cite evans2010 "Section 6.3"]` (Evans §6.3 is `L²` interior regularity for smooth coeffs, not DGNM / BMO / CZ `L^p`!) | Gilbarg & Trudinger (2001), Thms. 8.17, 8.20, 8.22, 9.9, Cor. 9.10; John & Nirenberg (1961); Giaquinta (1983); Stein (1970) | Add `gilbargtrudinger2001`, `johnnirenberg1961`, `giaquinta1983`, `stein1970`. |
| `DaPratoZabczykComplete.lean`, `DaPratoZabczykEndToEnd.lean` | `@[cite pazy1983 "Chapter 1"]` (deterministic `C₀`-semigroups, not SPDEs!) | Da Prato & Zabczyk (1992/2014), *Stochastic Equations in Infinite Dimensions*, Ch. 7 | Add `dapratozabczyk2014` (or `1992`). |
| `KreinRutmanTheorem.lean` | `@[cite brezis2011 "Ch. 6"]` (Krein–Rutman is not in Brezis Ch. 6) | Krein & Rutman (1948); Deimling (1985), *Nonlinear Functional Analysis*, Thms. 19.2–19.3 | Add `deimling1985` / `kreinrutman1948`. |
| `CompactSVDAndEckartYoung.lean`, `TraceClassAndSchatten.lean` | `@[cite brezis2011 "Ch. 6"]` (Brezis Ch. 6 stops at compact SA spectral theorem; no Ky Fan/Schatten/trace duality!) | Gohberg & Krein (1969), Ch. II–III; Simon (2005), *Trace Ideals and Their Applications* | Add `gohbergkrein1969` / `simon2005`. |
| `GrossHypercontractivity.lean`, `TalagrandKKLFriedgut.lean` | `@[cite kallenberg2021 "Chapter 27"]` (unverified chapter; missing primary refs) | Gross (1975), Nelson (1973), Talagrand (1994), KKL (1988), Friedgut (1998), O'Donnell (2014) | Add `gross1975`, `nelson1973`, `talagrand1994`, `kkl1988`, `friedgut1998`. |
| `SemilinearTorusSSC.lean`, `SemilinearTorusAdjoint.lean`, `BangBangEllipticControl.lean` | `@[cite casasm1986]` (Casas 1986 is state-constrained control, not semilinear SSC / bang-bang) | Casas & Tröltzsch (2002/2015), Tröltzsch (2010), *Optimal Control of PDEs* | Add `troltzsch2010`. |
| `KruzkovMonolithic.lean`, `KruzkovGlobalUniqueness.lean`, `KruzkovTheoremComplete.lean` | `@[main_result, folklore]` (**WRONG**: landmark 1970 theorem!) | Kružkov (1970), *Mat. Sb.* 81(123):228–255 | Add `kruzkov1970`; remove `folklore`. |
| `MertensNeymanEndToEnd.lean`, `MertensNeymanUniform.lean` | `@[main_result, folklore]` (**WRONG**: landmark 1981 theorem!) | Mertens & Neyman (1981), *Int. J. Game Theory* 10:53–66; Bewley & Kohlberg (1976) | Add `mertensneyman1981`, `bewleykohlberg1976`; remove `folklore`. |
| `ModicaMortolaND.lean` | `@[main_result, folklore]` (**WRONG**: landmark 1977 theorem!) | Modica & Mortola (1977), *Boll. Un. Mat. Ital.* B 14:285–299 | Add `modicamortola1977`; remove `folklore`. |
| `GlimmInteraction.lean` | `@[main_result, folklore]` (**WRONG**: landmark 1965 theorem!) | Glimm (1965), *Comm. Pure Appl. Math.* 18:697–715 | Add `glimm1965`; remove `folklore`. |
| `MultidimHomogenization.lean:2683` | Misplaced `@[main_result]` on `private theorem hasFDerivAt_neg_hjNormSq_sub_smul` | Move to `homogenization_rate_discounted` (`:2712`); cite Capuzzo-Dolcetta & Ishii (2001) + LPV (1987) | Fix attribute line + add `capuzzodolcettaishii2001`, `lpv1987`. |
| `PortmanteauAndKrylovBogoliubov.lean` | `@[cite kallenberg2021 "Chapter 19"]` (unverified chapter) | Billingsley (1999) Thm. 2.1; Krylov & Bogoliubov (1937) | Verify Kallenberg 3rd ed. chapter number. |
| `KrylovSafonovComplete.lean`, `KrylovSafonovFullHarnack.lean` | `@[cite evans2010 "Chapter 9"]` (Evans Ch. 9 is nonlinear PDEs, not Krylov–Safonov!) | Gilbarg & Trudinger (2001), Ch. 9; Caffarelli & Cabré (1995), Ch. 4 | Add `gilbargtrudinger2001`, `caffarellicabre1995`. |
| `WaveObservabilityComplete.lean`, `SchrodingerObservabilityComplete.lean`, `NLSGlasseyBoxTheorem.lean` | `@[cite evans2010 "Section 7.2"]` / `@[cite brezis2011 "Chapter 10"]` | Komornik (1994), Lions (1988), Cazenave (2003), Glassey (1977) | Add primary PDE references when cleaning citations. |
