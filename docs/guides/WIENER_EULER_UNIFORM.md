# Original continuous Euler–Maruyama strong convergence

[EulerMaruyamaUniform](../../OptimizationDynamics/Convergence/EulerMaruyamaUniform.lean)
constructs one actual original Wiener strong solution from autonomous globally
Lipschitz real drift and diffusion, a deterministic initial value, and any
finite nonnegative horizon `T`. Its explicit continuous Euler paths satisfy

```text
E[(sup_{t≤T} |X_t − Z̄_t|)²] ≤ C h       whenever N h = T.
```

The constant `C ≥ 0` precedes every mesh quantifier. The actual path supremum
is proved square-integrable. On the refining meshes `h_N = T/(N+1)`, the
expected squared uniform path error tends to zero. This is strong root
mean-square order one half in the uniform path norm.

[WienerEulerInterpolation](../../OptimizationDynamics/Probability/WienerEulerInterpolation.lean)
defines the path directly from the existing original-coordinate Euler states.
For each cell, it adds the frozen drift coefficient times its clipped time
increment and the frozen diffusion coefficient times its clipped original
Wiener increment. Every path is continuous, and every grid value agrees
pointwise with the original raw recursion. After the final cell the path
stays at its terminal raw state. Constant coefficients have the exact
clipped formula `x₀ + b min(Nh,t) + σ(W_min(Nh,t)−W_0)`.

For Borel coefficients the explicit paths are strongly adapted and predictable
in the original natural filtration. With globally Lipschitz coefficients,
they agree up to indistinguishability with the native Itô process of the
actual frozen predictable coefficient classes. The construction includes
zero horizons, zero steps and empty grids whenever the displayed full-grid
condition holds.

[WienerPathMoments](../../OptimizationDynamics/Probability/WienerPathMoments.lean)
proves actual drift and centered Itô path-maximum estimates:

```text
E[(sup |∫ β ds|)²] ≤ T ‖β‖²,
E[(sup |∫ β ds + ∫ γ dW|)²] ≤ 2 T ‖β‖² + 8 ‖γ‖².
```

Measurability of an almost surely continuous path supremum is derived on
compact separable time spaces by a measurable countable approximation.
The drift bound uses the original common-null-set time-integral identity
and pathwise Cauchy–Schwarz. The stochastic term uses the
[proved strong scalar Doob inequality](DOOB_L2.md).

[WienerEulerUniform](../../OptimizationDynamics/Probability/WienerEulerUniform.lean)
identifies the entire actual error path with the native Itô process of its
constructed coefficient-error classes. The existing grid mean-square bound,
derived solution time regularity and exact time-cell energies make both
error-class energies of order `h`. The displayed path-maximum estimates
then give one uniform-path error constant. The caller supplies no solution,
noise law, energy bound, maximal inequality or error recurrence.

The [regressions](../../OptimizationDynamicsTest/Probability/WienerEulerUniform.lean) check
a nonzero multiplicative-noise path at an interior half-step, predictable
Euler paths for discontinuous Borel drift, actual uniform strong convergence
for unbounded affine drift and diffusion with nonzero origin values,
exact zero expected path-maximum error for nonzero constant coefficients
on every full mesh, and an empty grid with positive step on a zero horizon.

These are classical scalar Euler–Maruyama estimates; no mathematical
originality is claimed. The original Brownian, integral and strong-solution
components retain their [exact source attribution](../UPSTREAM_COMPATIBILITY.md).
The registry discloses the scope of the Higham bibliographic comparison.
Weak-error rates, higher-order schemes, general initial laws, adaptive grids
and local, time-dependent or multidimensional coefficient classes remain
outside the theorem.
