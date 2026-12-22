# Optimization Dynamics

[![Lean v4.34.1](https://img.shields.io/badge/Lean-v4.34.1-315b88)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-276749)](LICENSE)
[![Website](https://img.shields.io/badge/Website-phierhager.github.io-1f6f5b)](https://phierhager.github.io/OptimizationDynamics/)
[![API Docs](https://img.shields.io/badge/API%20Docs-doc--gen4-4a6fa5)](https://phierhager.github.io/OptimizationDynamics/api/)
[![Knowledge Graph](https://img.shields.io/badge/Knowledge%20Graph-Interactive-2d6a4f)](https://phierhager.github.io/OptimizationDynamics/graph.html)

**Machine-checked convergence theory for optimization, stochastic control, PDEs, variational inequalities, and games — formalized in Lean 4.**

[Website](https://phierhager.github.io/OptimizationDynamics/) ·
[Knowledge Graph](https://phierhager.github.io/OptimizationDynamics/graph.html) ·
[API Reference](https://phierhager.github.io/OptimizationDynamics/api/) ·
[Theorem Registry](https://phierhager.github.io/OptimizationDynamics/registry/) ·
[Quick Start](#quick-start) ·
[Cite](#cite)

<a href="https://phierhager.github.io/OptimizationDynamics/graph.html">
  <img src="docs/assets/knowledge-graph-overview.png" alt="Interactive Knowledge Graph connecting Optimization Dynamics declarations to Mathlib" width="100%">
</a>

*Interactive [Knowledge Graph](https://phierhager.github.io/OptimizationDynamics/graph.html) — 326,789 declarations across Optimization Dynamics and its pinned dependencies, extracted directly from Lean's compiled environment.*

| **635 / 635** | **4,536** | **48,439** | **Standard axioms only** |
| :---: | :---: | :---: | :---: |
| Checked roadmap items | Permanent `ODR-…` theorem IDs | Audited declarations across `1,453` modules | Re-checked by `leanchecker` & `nanoda` |

---

## Explore on the website

Everything is published and searchable at **[phierhager.github.io/OptimizationDynamics](https://phierhager.github.io/OptimizationDynamics/)**:

| Section | What you'll find |
| --- | --- |
| **[Knowledge Graph](https://phierhager.github.io/OptimizationDynamics/graph.html)** | Zoomable circle-packed dependency atlas linking theorems to Mathlib foundations and downstream consequences |
| **[Mathematics](https://phierhager.github.io/OptimizationDynamics/mathematics.html)** | Variational analysis, monotone operators, convex/nonconvex optimization, control, RL, PDEs, differential & mean-field games |
| **[Results](https://phierhager.github.io/OptimizationDynamics/results.html)** | Formalized convergence rates, stability bounds, lower bounds, and counterexamples |
| **[Theorem Registry](https://phierhager.github.io/OptimizationDynamics/registry/)** | Permanent `ODR-…` IDs with pinned statements and per-theorem BibTeX / CSL-JSON / CFF citations |
| **[API Reference](https://phierhager.github.io/OptimizationDynamics/api/)** | Full `doc-gen4` module and declaration documentation |
| **[Guides](https://phierhager.github.io/OptimizationDynamics/guides.html)** | Core handbooks and topic guides (also in [`docs/README.md`](docs/README.md)) |
| **[Papers & Sources](https://phierhager.github.io/OptimizationDynamics/sources.html)** | Bibliography and source-to-theorem provenance (`docs/references.bib`) |

<a href="https://phierhager.github.io/OptimizationDynamics/graph.html">
  <img src="docs/assets/knowledge-graph-theorem.png" alt="Zoomed Knowledge Graph theorem dependency inspector for mirrorProx_ergodic_minty_gap_le_const_step" width="100%">
</a>

*Inspecting `mirrorProx_ergodic_minty_gap_le_const_step` inside `MirrorProx.Ergodic`: trace statement uses, proof dependencies, and downstream consequences interactively.*

---

## Quick start

Requires [elan](https://github.com/leanprover/elan) (the toolchain is pinned in [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build --wfail
lake env lean docs/GettingStarted.lean
```

```lean
import OptimizationDynamics

open OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → StrongDual ℝ E} {C : Set E} {x : E}

example (hx : VI.IsVISolution F C x) : x ∈ C := hx.mem
```

Use targeted topic imports for control, RL, games, PDEs, and distributed optimization, or `import OptimizationDynamics.All` for the full reusable library. Examples build separately with `lake build OptimizationDynamicsExamples`.

### Add to a Lake project

```lean
require OptimizationDynamics from git
  "https://github.com/phierhager/OptimizationDynamics.git" @ "v0.2.0"
```

---

## Cite

Software citations are generated from [`CITATION.cff`](CITATION.cff) (also available as BibTeX, RIS, CSL-JSON, and commit snapshots on the **[Cite](https://phierhager.github.io/OptimizationDynamics/citation.html)** page):

```bibtex
@software{hierhager2026optimizationdynamics_v0_2_0,
  author       = {Hierhager, Philip},
  orcid        = {https://orcid.org/0009-0009-9503-509X},
  title        = {Optimization Dynamics},
  year         = {2026},
  version      = {v0.2.0},
  date         = {2026-12-15},
  url          = {https://github.com/phierhager/OptimizationDynamics/releases/tag/v0.2.0},
  license      = {Apache-2.0},
  note         = {Lean v4.34.1 formalization. Repository: https://github.com/phierhager/OptimizationDynamics}
}
```

For individual theorems, use their permanent `ODR-…` entry in the **[Theorem Registry](https://phierhager.github.io/OptimizationDynamics/registry/)** and credit the mathematical source as well.

---

## Maintainer

**Philip Hierhager** — library architecture, Lean development, optimization, variational inequalities, stochastic methods, control, and learning dynamics.

## Contributors

Contributions of reusable mathematics, proofs, documentation, tests, and tooling are welcome — see [CONTRIBUTING.md](CONTRIBUTING.md) and [DESIGN.md](DESIGN.md). Contributors are credited in the Git history, [release notes](CHANGELOG.md), and the **[People](https://phierhager.github.io/OptimizationDynamics/people.html)** page.

*Optimization Dynamics grew out of research with Jan-Sebastian Höhener and Martin Bichler on learning dynamics, games, markets, and related applications.*
