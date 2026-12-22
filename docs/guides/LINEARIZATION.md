# Nonlinear fixed-point stability from the derivative

[Linearization](../../OptimizationDynamics/Dynamics/Linearization.lean) proves a
discrete indirect stability criterion from the original map and its derivative
at a fixed point. The map `f : E → E` is differentiable at `p`, `f(p) = p`, and
one positive power of its derivative `T` satisfies `‖Tᴺ‖ < 1`.

`nonlinear_power_stability` constructs a radius `R > 0`, a constant `C ≥ 1` and
a block rate `0 < q < 1` such that, for every `‖x-p‖ < R` and every natural `n`,
the actual native function iteration satisfies

`‖(f^[n]) x - p‖ ≤ C q^(n / N) ‖x-p‖`.

The exponent uses natural-number division. Each completed block of `N` steps
contracts geometrically, and the constant controls the intermediate steps.
Differentiability at `p` supplies a radial bound for `f^[N]`, using the native
derivative rule for iterates. A finite intersection of neighborhoods bounds all
prefixes. Induction then proves that the block trajectory remains inside the
constructed neighborhood. An invariant set or a trapping estimate is not an input.

`nonlinear_power_asymptotic_stability` proves attraction of a whole neighborhood
and Lyapunov neighborhood stability: for every `ε > 0` there is `η > 0` such
that `‖x-p‖ < η` keeps every actual iterate within `ε` of `p`. These power
criteria work over arbitrary nontrivially normed scalar fields and need neither
state completeness nor finite dimension. Only differentiability at the fixed
point is assumed; no derivative continuity on a neighborhood is required.

For complex Banach spaces, `nonlinear_spectral_stability` and
`nonlinear_spectral_asymptotic_stability` derive the positive block length and
all these conclusions from the original derivative's spectral radius being
strictly below one. They reuse the proved
[positive-power criterion](LINEAR_STABILITY.md), which in turn reuses native
Gelfand convergence. A norm bound below one on the original derivative is
unnecessary.

The [regressions](../../OptimizationDynamicsTest/Dynamics/Linearization.lean) use
`f(x,y) = (M*y + x², y²)` at zero. Its derivative can have arbitrarily large
norm, while its square vanishes. The theorem derives a local basin and
stability for every `M`. The actual first step displays the transient, and the
separate fixed point `(1,0)` proves that attraction is local. The real scalar
map `x ↦ x²` also exercises the power criterion directly over the reals.

These are sufficient conditions for local asymptotic stability of discrete
iterations. Instability criteria, the spectral boundary, real complexification,
and continuous-time indirect stability remain further parts of the program.
