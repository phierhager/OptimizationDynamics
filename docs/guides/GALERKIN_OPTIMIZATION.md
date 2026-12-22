# Uniform optimization of actual weak Galerkin controls

[The convergence theorem](../../OptimizationDynamics/Convergence/OptimalControl/Galerkin.lean)
constructs the discrete optimum and proves geometric convergence of the actual
projected-gradient path for every complete Galerkin trial subspace. Both its rate
and initial-error prefactor are computed from the original problem data and a
fixed feasible anchor, with no trial-space argument.

Let `U` and `H` be real Hilbert control and observation spaces, and let `V` be a
real inner product state space. The bounded weak form `a : V →L[ℝ] V →L[ℝ] ℝ`
has an explicit coercivity bound `c‖y‖² ≤ a(y,y)`, with `c > 0`. Fix a bounded
control load `B : U →L[ℝ] StrongDual ℝ V`, observation `C : V →L[ℝ] H`, forcing
`f`, target `yd`, and regularization `α > 0`. The control set `K` is closed and
convex, with prescribed initial control `u₀ ∈ K` and anchor `v ∈ K`.

For every complete linear trial space `W`, the existing Lax–Milgram construction
supplies the actual state `y_W(u)` satisfying

`a(y_W(u), w) = (B u + f)(w)` for all `w ∈ W`.

[The control-data module](../../OptimizationDynamics/OptimalControl/Elliptic/Galerkin.lean)
constructs the linear response `T_W` and shifted target `d_W` and proves that
the original reduced objective is exactly

`J_W(u) = ½‖C y_W(u) - yd‖² + (α/2)‖u‖² = ½‖T_W u - d_W‖² + (α/2)‖u‖²`.

It derives the common bounds

`M = ‖C‖‖B‖/c`, `D = ‖yd‖ + ‖C‖‖f‖/c`, `L = M² + α`,

so `‖T_W‖ ≤ M`, `‖d_W‖ ≤ D`, and the actual gradient
`T_W.adjoint (T_W u - d_W) + α • u` is `L`-Lipschitz and `α`-strongly monotone.
The form may be nonsymmetric, and neither the observation map nor the load map
needs to be injective. Completeness of the ambient state space is unnecessary
for this discrete optimization theorem.

[The actual dynamics](../../OptimizationDynamics/Dynamics/OptimalControl/Galerkin.lean)
iterate the native Hilbert metric projection of the computed gradient step,
starting at `u₀`. For `γ > 0` and `γ L² < 2α`, the theorem constructs a discrete
minimizer `p_W ∈ K`, proves norm convergence to it, and gives, for every `n`,

`‖u_W(n) - p_W‖ ≤ q^n E`,

where `q = sqrt(max(1 - 2γα + (γL)², 0)) < 1` and

`E = ‖u₀-v‖ + α⁻¹ [M(M‖v‖ + D) + α‖v‖]`.

The existing positive-regularization uniqueness theorem identifies this constructed
minimum uniquely. The anchor bound follows from the actual gradient and the
native strongly monotone VI dual-residual estimate. An optimizer, state inverse,
derivative certificate, convergent path, or mesh-dependent initial-error bound
is not an input. The generic tracking-control convergence theorem reuses the
existing projected-gradient contraction theorem; no parallel P0/P1 engine is added.

[The regression](../../OptimizationDynamicsTest/Core/GalerkinOptimization.lean) uses native
infinite-dimensional `ℓ²(ℕ;ℝ)` and the trial span of the first `n+1` coordinate
vectors. Nonzero forcing and a two-coordinate load/observation produce a coarse
active-constraint optimum `1/2` and refined interior optima `2/5`. It derives
`L=5`, `E=10`, and uses the same step `1/32` on every trial space. The actual
first iterate is `1/16`; the coarse and refined second iterates are respectively
`31/256` and `59/512`. Independently derived weak states and minima identify the
actual path's limit and verify the same geometric error bound for all trial spaces.

The two convergence headlines are classified as projected-gradient last-iterate
results and recorded as folklore. All 23 new public contracts are statement-pinned.
The construction reuses pinned native Lax–Milgram, adjoints, metric projection,
and the existing VI/projected-gradient foundations, with their original topology
and norm instances.

Roadmap entry 24.18 is Partial. This is a uniform algorithmic convergence theorem
for abstract coercive weak Galerkin problems in a fixed Hilbert control norm,
with exact weak solves and exact projections. Concrete Sobolev operators,
finite-element meshes and interpolation rates, mesh-dependent coordinate norms,
inexact state/adjoint solves, nonlinear and evolution problems remain in the
[P2 plan](P2_FORMALIZATION.md).
