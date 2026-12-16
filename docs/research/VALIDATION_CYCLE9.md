# Cycle 9 validation — 16 December 2026

This continues `ade5955` on the isolated `codex/resource-frontier` branch.
Lean/mathlib and numerical dependency pins are unchanged. The new comparison
changes the randomness coupling while preserving the oblivious marginal
expected-regret contract.

## Mathematical checks

- `Dynamics/OnlineLearning/SharedPerturbation.lean` defines actual shared-noise
  path loss and regret and proves their finite weighted expectation equals
  the existing CDF model on every fixed loss list. The scalar is drawn once;
  no independence-of-rounds assumption appears in the proof.
- `LowerBound/OnlineLearning/SharedPerturbation.lean` reuses the established
  local finite-law theorem to obtain a bound for the weighted mean of complete
  shared trajectories. It imports the earlier lower-bound module privately.
  The arbitrary finite-law proof is not duplicated.
- `Convergence/OnlineLearning/ScalarLogistic.lean` telescopes the actual binary
  log-partition potential, handles the terminal comparator, and adds a
  uniform CDF-error/total-variation term. It proves both bounded-loss and
  shared-path corollaries. Classical ingredients are marked folklore and
  classified using the library's convergence/provenance architecture.
- Three Lean regressions test tie-sensitive pathwise regret and the actual
  total-bit lower interface. There are no `sorry`, admitted regret premises,
  or numerical native-decision axioms in these additions.
- The general causal probe theorem and the variance separation have complete
  written proofs in [the research note](shared_randomness.md). They are not
  Lean theorems. Exact finite audits supplement, rather than replace, those
  proofs. The canonical quantile generator and complete Python programs
  remain outside the formalized boundary.
- A separate written entropy/majority argument records the stronger
  full-feedback binary-action randomness lower bound. Classical interval
  sampling gives a linear expected-bit upper order when exact probabilities
  are available. These are comparison baselines, not original discoveries,
  Lean claims or new measurements. Exact-CDF computation remains a resource.

## Computational checks

- All 76 ordered-prox/codec/learning tests pass with optional GMP/MPFR
  installed. The thirteen new tests cover every small noise word and exact
  oblivious expectation, bigint overflow fallback, uint64 conversion,
  invalid inputs, seed/quantile/score/randomness corruption, all finite
  causal outcomes and fresh feedback probabilities, forged cold budgets,
  continuous reuse paths, a sharp atomic/tie pair witness and the actual
  random global comparator.
- The new comparison retains 48 independently certified traces and 5,376
  decisions on the exact sixteen cycle-7 inputs, rates, bit cap and action
  seeds. Source bytes have SHA256
  `d46265c8cba4268aa57daa40d500f4df40cac21a5bce4b06128962d92a74683f`;
  all source-case identities and common expected-policy intervals agree.
- Actor and actor-plus-trace-audit timings each retain three rotated runs.
  The complete-job experiment retains 144 fresh-process jobs, including
  parent input staging, interpreter/imports, all audits, proof serialization
  and hashes. The final timing run includes the completed verifier's input
  validation and runs without concurrent local proof builds or audits.
  The shared virtualized host is not CPU-isolated; no confidence intervals
  or hardware-wide speed claims are established.
- The independent checker reconstructs each one-time quantile, checks every
  integer score/tie, validates bit/packet accounting and three cold proof
  hashes/phase records per method. Native RSS uses the current executable's
  `/proc/self/status` after serialization. Lifetime `rusage` is separately
  retained and is not used as current-process peak memory.
- Three exact causal cases check all 768 shared-noise outcomes and all
  448 possible fresh feedback histories, including zero-probability branches
  in the probability sum. Every checked loss is unit bounded; prefix movement,
  finite rational precision, feedback count and fixed horizon are charged.
  Fresh comparators are evaluated branchwise under the fresh process's own
  history law; shared-run frequencies and a fixed comparator are not substituted.
  Conditional averaging for independent current fresh draws is valid.
  No Monte Carlo is used.
- Standard-library standalone audits accept the prior 80 MPFR traces with
  the extracted common cold-job checker, the 48 new shared/fresh traces,
  and the three causal/risk cases. Verifier imports were checked to exclude
  NumPy, GMP/MPFR, actors and quantile generators. Research CI runs these
  saved-certificate checks before dependency installation.
- Ruff `E,F,I,B,UP` and formatting checks pass for the additions. Existing
  cold-job verifier tests still reject forged proof sizes and memory sources.
- Five further exact continuous-uniform cases check 1,445 reachable
  conditional block paths. The checker partitions all possible integer
  thresholds independently, then convolves the joint state/loss law. It
  rejects an altered causal decision or a deterministic replacement for
  the random global comparator. The sharp `5/4` two-round learner-loss
  constant has both uniform and atomic tie-sensitive witnesses.
- The new arbitrary-law refresh obstruction, comparison-capacity bound
  and matching `sqrt(T)+T/M+(T-m)` composition have complete written
  proofs in [the refresh note](perturbation_refresh.md). They remain
  candidate original results with unresolved external priority and are
  not part of this cycle's Lean-checked theorem claims.

## Library and integration checks

The full quality script covers warning-free builds, headers, import layering,
environment/provenance linters, minimal imports, standard-axiom audit,
citations/literature names and statement pins. The new FPL vocabulary entry
and three convergence names require regenerated citation/result/name indexes;
none of the new statements is tagged as a headline result.

`scripts/check_all.sh --lean-only` passes 4,242 build jobs, minimal imports
and all listed gates. It checks 5,241 declarations in 325 modules using only
standard axioms. `All` covers 324 modules; the default closure stays at 28.
There are 352 provenance records, 133 classified results, 301 headline
entries and 146 unchanged statement pins. A separate `leanchecker` process
replays the three new module roots after importing their dependencies; this
uses Lean's kernel, not an external proof assistant or an external archive
replay. The newly classified names follow the library's outcome naming rules.

The parallel peer branch was fetched read-only at
`91332abe7bb2efcb6c18d66f7de320d62372c079`. Its mathematical files are not
edited. New formal modules have distinct ownership. Generated `All` and
metadata/index files need regeneration from the combined module export at
integration; the independent research records and algorithms stay separate.

A disposable detached preview at `/tmp/optimization-cycle9-compat` merged
the peer into the saved cycle-9 formal code without changing either branch.
Only `docs/CITATIONS.md`, `docs/LITERATURE_NAMES.md` and `docs/RESULTS_MATRIX.md`
conflicted. After both metadata inputs merged automatically, those three
outputs were regenerated from the combined declarations. The resulting
preview has no unresolved paths or staged whitespace errors.

The combined `All` has 504 modules and builds successfully (4,436 jobs),
including the peer's pinned fixed-point library. Its environment/provenance
linters pass; the new shared-perturbation, CDF-transfer and finite-law
regressions build. The joint audit checks 8,444 declarations in 511 modules
with only standard axioms. The combined indexes contain 905 provenance
records, 234 classifications and 767 headline entries. A separate kernel
replay of the three new research module roots also passes in this merged
dependency environment. This is a joint-library and targeted-regression
check, not a claim that every peer example/test or its minimal imports was
rerun. The generated combined indexes stay in the preview; the independent
branch retains the correct indexes for its own module graph.

The peer's finite-prefix product-law APIs were read for future conditional
analysis and credited in the bibliography. No duplicate product-law or
sampling-history formalization was introduced. The new refresh/composition
paper and continuous experiment add no further Lean declarations beyond
the code tested in that joint preview.

No push, publication, merge into the peer branch or replay of the OpenAI/ACU archives
is part of this checkpoint. Primary Ulam/Scholze and adaptive-FPL literature
access remains unresolved, while independent work continues. The goal stays
active; these scoped results do not complete M1–M7.
