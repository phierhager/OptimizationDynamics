# Unbounded Joint Connectivity and Asynchronous Consensus (`21.04`, `21.07`)

This note documents the upgrade of Section 21 roadmap entries `21.04` and `21.07` from `Partial`
to `Checked` across arbitrary real Banach and inner product spaces.

## `21.04`: Joint connectivity conditions (`EventualConnectivity.lean`)

* `transitionMatrix_pos_of_eventual_blocks` (`[blondel2005]`): exact entrywise lower bound across
  `(|V| - 1)`-superblocks of arbitrary monotone, possibly growing block partitions `[t k, t (k+1))`
  with per-block edge/self-loop floors `η k > 0`.
* `eventual_block_banach_consensus` (`[blondel2005]`): row-stochastic growing-block consensus on
  any complete real normed (Banach) space `E` whenever the superblock floors `δ k` satisfy
  `¬ Summable (fun k ↦ (|V| : ℝ) * δ k)` (no uniform `B`-boundedness or double stochasticity).
* `moreau_unbounded_eventual_consensus` (`[moreau2005]`): doubly stochastic graph-respecting
  matrices with uniform self-loop/edge floor `η > 0` converge to `avgVec x₀` in both state norm and
  `consensusEnergy` on any real inner product space `H` under `IsEventuallyWeaklyConnected Adj`
  (zero uniform `B`-boundedness and zero summability assumptions), proved via a finite-span basis
  lift and a Lyapunov cut-separation argument.
* `unbounded_joint_connectivity_hilbert_consensus` (`[moreau2005]`): direct specialization to
  `IsEventuallyJointlyConnected Adj`.

## `21.07`: Asynchronous consensus and optimization (`AsyncUnboundedAndOpt.lean`)

* `async_bounded_delay_banach_consensus` (`[tsitsiklis1986]`): Hahn–Banach lift of bounded-delay
  asynchronous consensus (`τ t i j ≤ D`, `τ t i i = 0`) to arbitrary complete real normed spaces
  `E` with sharp constant-`1` geometric contraction of `delayNormDiam D x t` over blocks of length
  `H = (|V| - 1) * (B + D) + D`.
* `totally_async_unbounded_delay_consensus` (`[tsitsiklis1986]`): totally asynchronous unbounded
  delays (`t - τ t i j → ∞`, zero uniform bound `D`) on complete real normed spaces `E` via
  tail-diameter shrinking epochs with `¬ Summable δ`.
* `partially_async_delayed_comm_perturbation_bound` (`[tsitsiklis1986]`): geometric-to-neighborhood
  tracking bound on `delayNormDiam D x (k * H)` under simultaneous communication delays
  `τ t i j ≤ D` and additive perturbations `‖e t i‖ ≤ ε`, proved by coupling to an unperturbed
  delayed trajectory and applying Hahn–Banach.
* `partially_async_dgd_ergodic_le` (`[tsitsiklis1986]`): heterogeneous convex (possibly nonsmooth)
  distributed gradient optimization over time-varying `B`-jointly strongly connected doubly
  stochastic graphs on any real inner product space `H` with bounded gradient delays `σ t i ≤ D`,
  yielding explicit ergodic optimality-gap bounds in `D` and `M / (1 - ρ)`.
