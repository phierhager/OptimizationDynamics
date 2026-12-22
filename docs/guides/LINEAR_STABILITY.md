# Spectral-radius stability for actual linear iterations

[LinearStability](../../OptimizationDynamics/Dynamics/LinearStability.lean) reuses the
pinned mathlib's Gelfand formula. For an element `a` of a complex Banach algebra,
`spectral_power_bound` proves that every positive rate `q` strictly above the
original spectral radius admits a constant `C > 0` such that

`‖aⁿ‖ ≤ C qⁿ` for every natural `n`.

Gelfand convergence controls the tail of the power sequence. A finite prefix
constructs the multiplicative constant, including its initial transient. There
is no assumption that the original norm is smaller than the requested rate.

`spectral_radius_stability` proves the equivalence between spectral radius
strictly below one and norm convergence of the actual powers to zero.
`spectral_radius_power_criterion` also characterizes this condition by
`‖aᴺ‖ < 1` for some positive natural `N`. These statements allow arbitrary complex
Banach algebras; finite dimension and diagonalization are unnecessary.

For a continuous linear map `T : E →L[ℂ] E` on a complex Banach space,
`linear_spectral_bound` gives one geometric estimate for every actual iterate
and every initial state:

`‖(T^[n]) x‖ ≤ C qⁿ ‖x‖`.

`linear_spectral_stability` proves that spectral radius below one is equivalent
to such a uniform estimate with `0 < q < 1`. The selected rate and constant are
conclusions obtained from the original operator. `linear_iteration_tendsto_zero`
then proves convergence of the native function iteration from every initial
state. The equivalence concerns uniform stability in operator norm. It does not
assert an infinite-dimensional converse from pointwise convergence alone.

The [regressions](../../OptimizationDynamicsTest/Dynamics/LinearStability.lean) use the
nonnormal map `(x,y) ↦ (M*y,0)`. Its spectral radius is zero for every `M`, its
operator norm is at least `M ≥ 0`, its first actual step amplifies a unit input
by `M`, and all later steps vanish. The geometric bound therefore permits a
large transient. A unit-modulus scalar guards the strict radius inequality.
Halving on the complex sequence Hilbert space `ℓ²(ℕ;ℂ)` exercises the theorem
without a finite-dimensional instance.

Real operators through complexification, continuous-time spectral stability,
and nonlinear linearization criteria remain further parts of the program.
