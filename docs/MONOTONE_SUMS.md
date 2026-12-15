# Maximal monotone sums

`OptimizationDynamics.Operator.Perturbation` proves
`SetValuedOperator.IsMaximallyMonotone.add_of_lipschitz`. On an arbitrary complete real inner
product space, if `A` is a maximal monotone graph and `F` is an everywhere-defined monotone
map with a finite global Lipschitz bound `L`, then `A.add (ofFunction F)` is maximal monotone.
The graph `A` may have empty values at some inputs. The bound `L` may be zero.

The theorem constructs the needed resolvent of `A` using the existing Minty surjectivity
theorem. The parameter `γ = (L + 1)⁻¹` is positive and satisfies `γ L < 1`. For any target `z`,
the map `x ↦ J_A (z - γ F x)` is a contraction. Its Banach fixed point solves the sum's
resolvent inclusion, and totality of that resolvent proves maximality. The caller supplies
the mathematical maximality, monotonicity and Lipschitz hypotheses.

The existing lower-level `isMaximallyMonotone_add_ofFunction` interface remains available for
algorithms that already have a particular total resolvent and a short enough parameter.
The new interface chooses both internally. After importing `OptimizationDynamics.Operator.Minty`,
the resulting maximal graph also has its constructed `IsMaximallyMonotone.resolventMap` at
every positive parameter. The theorem concerns maximality; existence of a zero requires
further assumptions.

[Checked regressions](../OptimizationDynamicsTest/MonotoneSums.lean) construct the resolvent of
the nonlinear perturbation `F(x) = max x 0`, obtaining `z / 2` for `z ≥ 0` and `z` for `z < 0`.
A second example starts from the vertical graph at zero, which is empty at every nonzero
input, and adds a constant field with Lipschitz constant zero. Its constructed resolvent is
the constant zero map.

The sum result is the Lipschitz monotone perturbation case of the theory in Bauschke and
Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017).
General constraint-qualified sums of two arbitrary maximal monotone graphs remain outside
this interface's scope.

`Operator.BrowderMinty` also proves maximality of individual everywhere-defined monotone
hemicontinuous Hilbert-space maps without requiring a global Lipschitz bound. It applies
Browder–Minty surjectivity to `Id + T`; the [nonlinear inverse guide](NONLINEAR_INVERSES.md)
describes the exact hypotheses and the constructed inverse and VI solution maps.
