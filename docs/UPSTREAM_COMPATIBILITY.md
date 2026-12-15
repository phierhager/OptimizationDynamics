# Upstream compatibility audit

Observed on 2026-12-15. The repository pins Lean/mathlib v4.34.1 and mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The selected environment already contained the
same mathlib revision, so the development used its existing cache without changing the manifest.

The following `lean-toolchain` files were read through the connected GitHub provider before
adding external dependencies. Blob IDs identify the inspected file content, not a tested
whole-project revision.

| Project | Observed Lean pin | Toolchain file blob |
| --- | --- | --- |
| [MDPLib](https://github.com/formalproofs/MDPLib/blob/main/lean-toolchain) | `v4.37.0-rc1` | `7dde2f2883827dbc3a1d8da5a7dcc13fc1be4413` |
| [RL Theory in Lean](https://github.com/ShangtongZhang/rl-theory-in-lean/blob/main/lean-toolchain) | `v4.22.0-rc3` | `fff0a20c4c8c333347c54f521c8d202b478fbf06` |
| [BrownianMotion](https://github.com/RemyDegenne/brownian-motion/blob/master/lean-toolchain) | `v4.36.0-rc2` | `9b8f26832579c0d872b03e43784c74f9bdf83070` |
| [formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/blob/main/lean-toolchain) | `v4.36.0` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess/blob/main/lean-toolchain) | `v4.35.0` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |

Different pins establish that these are not already checked dependencies of the current
v4.34.1 build. They do not prove that a port is impossible. No source-level compatibility,
license, or completeness assessment is claimed from toolchain inspection alone. A follow-up
integration must select a full commit, review the mathematical definitions and theorem
assumptions, reconcile Lean/mathlib versions, and run both projects' checks before adoption.

The current additions reuse mathlib's `Kernel`, `IsMarkovKernel`, `PMF`, Ionescu–Tulcea
trajectory construction, and Banach fixed-point theorem. They reuse Optimization Dynamics'
simplex, product mixed strategies, finite minimax theorem, and provenance infrastructure.
Brownian motion, Itô calculus, and SDE theory are not reimplemented.

The TorchLean blueprint and LMLExplore reading material in the supplied research program
remain discovery resources; their source repositories and toolchains were not audited here.
