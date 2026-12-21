# Stackelberg Games, Bilevel Reformulations, and Price of Stability (`10.09`, `10.10`, `10.22`)

This guide summarizes the `Checked`-grade upgrades for Section 10 entries `10.09`, `10.10`, and
`10.22` (building directly on `Stackelberg.lean`, `CongestionAndEfficiency.lean`,
`ParametricOptimization.Berge`, and `VI/KKT`).

## 1. Stackelberg Games (`10.09`) — `OptimizationDynamics/Game/StackelbergGeneral.lean`

- `exists_optimistic_stackelberg_berge` (`[berge1963]`): Arbitrary topological spaces `X, Y` (no
  separation axioms or finite-dimensionality), continuous nonempty compact-valued follower
  correspondence, and graph-continuous losses imply continuity of `followerValue`, upper
  hemicontinuity with nonempty compact values of `followerBR`, and existence of an optimistic
  Stackelberg equilibrium.
- `pessimistic_loss_upper_semicontinuous_berge` (`[berge1963]`): Worst-case leader loss is upper
  semicontinuous under Berge hypotheses (contrasting with optimistic lower semicontinuity).
- `exists_pessimistic_stackelberg_of_lhc` (`[loridan1996]`): General non-unique pessimistic
  Stackelberg existence on arbitrary topological spaces when `followerBR` is lower hemicontinuous.
- `exists_pessimistic_stackelberg_of_const_follower_loss` (`[loridan1996]`): Exact non-unique
  pessimistic existence when the follower's problem is independent of the leader's action.
- `exists_eps_pessimistic_stackelberg_berge`, `eps_pessimistic_value_limit_of_compact`
  (`[loridan1996]`): Loridan–Morgan `ε`-pessimistic regularization — unconditional existence for
  every `ε > 0` via lower hemicontinuity of the strict `ε`-best-response correspondence, and
  convergence of the optimal `ε`-pessimistic value to the exact pessimistic infimum as `ε → 0⁺`.
- `exists_optimistic_stackelberg_reflexive` (`[brezis2011]`): Existence on arbitrary reflexive real
  Banach spaces with bounded closed convex strategy sets and weakly LSC/continuous losses.
- `exists_stochastic_optimistic_stackelberg` (`[berge1963]`): Two-stage stochastic expected-loss
  Stackelberg existence on arbitrary measure spaces `(Ω, μ)` with integrable dominating envelopes.
- `optimistic_stackelberg_value_continuous_berge` (`[berge1963]`): Parametric value continuity and
  equilibrium correspondence upper hemicontinuity over arbitrary topological parameter spaces.

## 2. Bilevel Reformulations (`10.10`) — `OptimizationDynamics/Game/BilevelReformulation.lean`

- `optimistic_iff_kkt_mpec_convex` (`[dempe2002]`): Convex Slater lower-level KKT–MPEC equivalence
  on arbitrary real normed spaces `Y` and arbitrary leader spaces `X`.
- `optimistic_iff_lagrangian_vi_mpec_convex` (`[dempe2002]`, `[facchinei2004]`): Equivalent
  parametric primal-dual Lagrangian VI–MPEC reformulation.
- `optimistic_feasible_implies_exists_kkt_mpec`, `mpec_value_le_bilevel_value_nonconvex`,
  `optimistic_of_mpec_min_and_follower_br` (`[dempe2002]`): Nonconvex lower-level KKT–MPEC
  necessary conditions, global value lower bound, and recovery sufficiency under strict Fréchet
  differentiability and active-constraint descent (MFCQ).
- `nonconvex_bilevel_clarke_mpec_necessary` (`[clarke1990]`, `[dempe2002]`): Clarke nonsmooth
  equality–inequality KKT–MPEC necessary condition for locally Lipschitz nonconvex lower-level
  objectives and inequalities with linearly independent strictly differentiable equalities.
- `is_local_min_exact_penalty_of_partial_calmness`, `optimistic_of_exact_penalty_global_min`
  (`[ye1995]`): Ye–Zhu partial calmness exact penalization and global sufficiency.
- `value_function_convex_of_jointly_convex` (`[dempe2002]`): Convexity of the lower-level value
  function on real vector spaces without topology or dimension assumptions.

## 3. Price of Stability (`10.22`) — `OptimizationDynamics/Game/PriceOfStability.lean`

- `shapley_cost_sharing_pos_le_harmonic`, `exists_shapley_cost_sharing_pos_ge_harmonic`
  (`[anshelevich2008]`): Exact `H(n)` Price of Stability upper bound for finite Shapley fair
  cost-sharing games and tight `H(n) / (1 + ε)` unique-equilibrium lower-bound family for all
  `n ≥ 1`, `ε > 0`.
- `affine_congestion_pos_le_one_add_inv_sqrt_three` (`[christodoulou2005]`): Sharp `1 + 1 / √3`
  Price of Stability upper bound for all finite unweighted affine atomic congestion games (improving
  the prior `PoS ≤ 2` bound).
- `discrete_braess_affine_pos_ge_four_thirds`: 2-player, 4-resource discrete Braess affine
  congestion game with dominant-strategy unique pure Nash equilibrium attaining `PoS = 4 / (3 + ε)`.
- `WeightedDemandCongestionGame.is_potential_weighted_affine`,
  `exists_pure_nash_weighted_affine_congestion`, `weighted_affine_fip`,
  `weighted_affine_congestion_pos_le_two` (`[fotakis2005]`): Exact weighted affine potential, pure
  Nash existence, finite improvement property, and `PoS ≤ 2` for weighted congestion games.
- `pigou_wardrop_pos_eq_four_thirds` (`[roughgarden2015]`): Tight `PoS = PoA = 4 / 3` lower bound
  on the 2-edge Pigou affine Wardrop routing model.

## Literature References

- `anshelevich2008` (`doi:10.1137/070680096`)
- `berge1963` (already in `docs/references.bib`)
- `brezis2011` (already in `docs/references.bib`)
- `christodoulou2005` (`doi:10.1007/11561071_8`)
- `clarke1990` (already in `docs/references.bib`)
- `dempe2002` (`doi:10.1007/b101970`)
- `facchinei2004` (already in `docs/references.bib`)
- `fotakis2005` (`doi:10.1016/j.tcs.2005.09.024`)
- `loridan1996` (`doi:10.1007/BF00121269`)
- `roughgarden2015` (already in `docs/references.bib`)
- `ye1995` (`doi:10.1080/02331939508844060`)
