# Interactive knowledge graph

The academic site includes a map of every declaration in the library and its pinned mathlib
(`graph.html`). Each point is a theorem, definition, structure or instance. Its links are the
constants that the kernel-checked statement and proof actually use. The graph is regenerated from
the compiled Lean environment; nothing in it is maintained by hand.

## What a point shows

Selecting a declaration opens a panel with:

- its kind, module, package, and flags (main result, registry entry, DOI, literature source,
  deprecated, private);
- the informal statement and the permanent result ID, version, DOI and citation files when the
  [theorem registry](RESULT_REGISTRY.md) records it;
- the pretty-printed formal statement, split into its assumptions and conclusion;
- the axioms its proof depends on, its provenance and literature source, and its taxonomy;
- its Lean source at the pinned commit (embedded for this library, fetched on demand for mathlib),
  with links to the API reference and the source file;
- its foundations and consequences. **Trace** highlights the transitive closure of verified
  dependencies in either direction, up to a chosen depth and at most 2,000 declarations.

## Verified and inferred relationships

| Edge | Origin | Status |
|---|---|---|
| Used in the statement | Constants in the elaborated type, and in constructor types for inductive types | Verified |
| Used in the proof or definition | Constants in the elaborated proof term or definition body | Verified |
| Mentioned in the documentation | Backticked names in a docstring, resolved inside the declaration's namespaces | Inferred |
| Shares a literature source | Results citing the same `docs/references.bib` entry, linked to the most central one | Inferred |
| Stated in the namespace of | `T.f` and a type or definition `T` | Inferred |

Verified edges are drawn solid and inferred edges dashed, and the legend can hide each kind. An
inferred edge is only added when no verified edge already links the pair in either direction, so
inferred edges never duplicate or overrule kernel evidence.

Compiler artefacts do not become points. Constructors, projections, recursors and generated
lemmas (`.eq_1`, `.congr_simp`, ...) are folded into the declaration they belong to. Auxiliary
definitions (`_proof_`, `match_`, ...) are expanded to the declarations they use. Tactic, linter
and meta-programming modules are excluded by configuration.

## Pipeline

1. `lake exe knowledgegraph` (`scripts/KnowledgeGraph.lean`) imports the configured roots, walks
   the environment in parallel and writes one JSON line per declaration.
2. `scripts/knowledge_graph.py` lays out the graph and writes static, sharded assets:
   - `meta.json` describes clusters, modules, routes, topics and the legend;
   - `nodes.bin` holds float32 positions, kinds, flags and importance;
   - `names.txt` holds the declaration names;
   - `edges/` stores the adjacency in both directions as delta-encoded varints, in shards of about
     200 KB;
   - `details/` holds this library's records and `upstream/` the quoted mathlib documentation.
3. `site/graph/graph.js` renders the map with WebGL and loads shards only when a declaration is
   selected. No libraries are needed.

The layout is deterministic, with no force simulation. Directories and modules are packed as
nested circles, and each module's declarations lie on a sunflower spiral (types first, then
definitions, then theorems in source order). Siblings that depend on each other are placed next to
each other. The hue of a region follows its top-level domain, with this library emphasised. Zooming
reveals domain names, then module names, then declaration names. At overview scale, aggregated
routes show the strongest dependencies between domains.

The full export of the pinned mathlib takes a few minutes on a four-core runner and several
gigabytes of memory. Building the assets takes under a minute. The viewer downloads only
`meta.json`, `nodes.bin` and `names.txt` before the first frame. Every CI run writes the current
declaration and edge counts to its job summary.

## Configuration

`docs/knowledge_graph.toml` selects the exported roots, included and excluded module prefixes,
the packages with full detail, the emphasis of this library, readable cluster names, and the
maximum data size. The library itself is the root package of `lake-manifest.json`, and the Lean
version shown is read from `lean-toolchain`. If the data would exceed `max_megabytes` (for
example after mathlib grows), the build fails. The publication workflow then deploys the site
without the graph page and records a warning, rather than exceeding the GitHub Pages limit. Changing
it, any Lean source, the toolchain or the manifest changes the extraction cache key.

## Regeneration

- `.github/workflows/knowledge-graph.yml` exports the graph on pull requests and pushes that touch
  Lean sources, pins or the graph code. It runs the content audit on the result, writes
  statistics to the job summary and uploads a standalone preview as an artifact.
- `.github/workflows/publication.yml` exports the graph (cached by the same key) and passes it to
  `scripts/build_site.py --knowledge-graph`. A failure there is reported, and the site is then
  published without the graph instead of blocking the academic pages.

Local preview:

```bash
python3 scripts/knowledge_graph.py extract --reuse
python3 scripts/knowledge_graph.py preview /tmp/knowledge-graph
python3 -m http.server --directory /tmp/knowledge-graph
```
