# First theorem archive: publication and attribution review

**Status: published; public archive bytes verified against the approved SHA-256.**

Permanent ID: `ODR-f362affc292a5ec584b0ee8a32df3753`, revision 3.
Metadata subject SHA-256: `bf04ff496c7541de78e492a94a4a5a396e475cde4d658ee180866eb3d1f24366`.

## Mathematical statement

**A coefficient-level obstruction to local weighted Minty conditions**

Let A, B, b, s : ℝ → ℝ satisfy the assumptions below. For any strictly positive continuous local weight ω(c,z) on D = {(c,z) : 0 < c < 1 and c < z < 1}, and every ε > 0, there is δ > 0 with 1/2 + δ < 1 and a globally C¹ function y that vanishes outside (1/2, 1/2 + δ), with |y(c)| ≤ ε/4 and |y′(c)| ≤ ε/4 for every real c. The perturbed profile β = b + y is continuous and strictly increasing on [0,1], satisfies c ≤ β(c) ≤ 1 there, and has β′(c) > 0 on (0,1).

Define Fβ(c) = ω(c,β(c)) [A(c) − B(c)(β(c)−c)/β′(c)] for 0 < c < 1, and Fβ(c) = 0 otherwise. Then Fβ is continuous with support contained in [1/2, 1/2 + δ], belongs to every Lᵠ(ℝ) for 1 ≤ q ≤ ∞, and ∫₀¹ Fβ(c)(β(c)−b(c)) dc > 0. Thus the local weighted Minty inequality at b fails for every such weight, under arbitrarily small C¹ perturbations of the profile difference. No auction distribution, bidder count or identity B = −A′ is assumed.

## Exact assumptions

1. The domain and scalar field are ℝ, with Lebesgue measure for the integrals and Lᵠ spaces.
2. A, B and s are continuous on (0,1); b is continuous on [0,1]. No endpoint continuity of A or B is assumed.
3. For every c ∈ (0,1), b is differentiable at c with derivative b′(c) = s(c), and s(c) > 0.
4. For every c ∈ (0,1), A(c) > 0 and c < b(c) < 1.
5. For every c ∈ [0,1], c ≤ b(c) ≤ 1.
6. For every c ∈ (0,1), the stationarity identity A(c)s(c) = B(c)(b(c)−c) holds.
7. ω : ℝ² → ℝ is continuous and strictly positive on D = {(c,z) : 0 < c < 1, c < z < 1}; no differentiability or endpoint extension of ω is assumed.
8. ε is an arbitrary strictly positive real number. The smallness bounds apply to y = β−b; b itself is not assumed C¹ at the endpoints.

## Literature, potential contribution and uncertainty

**Novelty confidence: low. Assessment: automated; no human novelty certification or independent review.**

The formal statement isolates coefficient-level assumptions beyond the auction family in Proposition 2.8 of arXiv:2611.28897v2. A=1, B(c)=1/(1−c), b(c)=(c+1)/2 satisfy these assumptions but violate B=−A′, as checked in Lean. However, the paper already proves the weighted local Minty obstruction using the same bump construction. After the initial derivation of positivity and stationarity, its Appendix A.3 argument (A.5)–(A.6) uses precisely the coefficient-level data isolated here. The extension therefore appears to be a direct abstraction of an existing proof. Strictly broader statement scope is verified; substantive mathematical originality is not established. This archival record makes no certified originality claim.

Potential contribution: An explicit coefficient-level statement, a machine-verified proof, a checked example outside the source theorem’s auction assumptions, and an independently reproducible mathematical research object. A substantive new mathematical generalization is possible but currently weakly supported; the existing proof may already imply it.

The comparison example `A=1`, `B(c)=1/(1−c)`, `b(c)=(c+1)/2`, `s=1/2` and
its violation of the auction identity `B=−A′` are checked in
[scripts/RegistryScopeTest.lean](../../scripts/RegistryScopeTest.lean).

Closest literature:

- [Bichler, Hierhager and Höhener, Proposition 2.8 and Appendix A.3](https://arxiv.org/html/2611.28897v2):
  the weighted local Minty obstruction and bump proof are already present.
- [Bichler et al., §5.1](https://arxiv.org/html/2311.15398v2): unweighted first-price Minty failure.
- [Höhener and Bichler, Supplement S3.2.1](https://arxiv.org/html/2605.17607v2): local Bayesian Bertrand Minty failure.
- [Lubin, §§4.3 and 6.1](https://arxiv.org/html/2611.04545v1): derivative coercivity and fixed-grid Minty balls with shrinking radius.

The literature searches are not exhaustive. The source paper’s proof appears directly adaptable to this abstraction; the claimed weighting phenomenon and bump construction are prior work. No human or independent novelty certification is recorded or required for archival publication. The claim excludes derivative-dependent/nonlocal weights and does not exclude other Lyapunov methods. The arXiv API was rate-limited; public HTML full texts were inspected. Confidence is an automated assessment, not a probability or proof of originality.

## Attribution

**Philip Hierhager is the sole mathematical author and formalizer of this result.**
ORCID: `0009-0009-9503-509X`; GitHub: `phierhager`.
This follows the author's explicit correction in the publication review. Coauthors of the cited
paper are credited as prior literature, not as theorem-deposit authors.

## Machine verification

Lean v4.34.1; transitive axioms `propext`, `Classical.choice`, `Quot.sound` only.
Immutable proof commit: `507fe2441133945ed1effb6a1507cc1d3973425f`.
The semantic fingerprint includes reachable project definition bodies and all pinned upstream
source revisions. The deposited archive will include the full proof source closure and independent
instructions for reproducing the type, semantic fingerprints and axiom audit.

## One publication approval

Machine verification, citation eligibility and novelty assessment are separate. No personal
novelty attestation is requested. The private Zenodo draft supplied the actual DOI, metadata and archive SHA-256.
The required human decision covered the
**archival publication and attribution**, with the uncertainty above preserved. A DOI identifies
the archived result; it does not certify originality, independent review or journal publication.

## Published archive and approval

- Public Zenodo record: [25291525](https://zenodo.org/records/25291525).
- Published version DOI: [10.5281/zenodo.25291525](https://doi.org/10.5281/zenodo.25291525).
- Concept DOI: [10.5281/zenodo.25291524](https://doi.org/10.5281/zenodo.25291524).
- Result revision: **3**; sole author/formalizer: **Philip Hierhager**.
- Archive: `ODR-f362affc292a5ec584b0ee8a32df3753-v3.zip`, 14,963,673 bytes.
- Archive SHA-256: `8aaae5a8512ba5750660bfb582846fa4bddee4c08d42807dc23023d0da435df7`.
- Metadata SHA-256: `bf04ff496c7541de78e492a94a4a5a396e475cde4d658ee180866eb3d1f24366`.
- Publication intent SHA-256: `d98482d3e4da6f8cfa9ad7ae47632a3719d3baff6cac070868eab292e53feb13`.

The actual private archive was downloaded and matched this SHA-256. The standalone verifier also
reproduced its theorem type, definition fingerprints, pinned dependencies and transitive axioms.
Publication approval covers this exact archive and attribution, with automated **low** novelty
confidence and no assertion of certified originality or independent review.

Philip Hierhager explicitly approved this exact archive and attribution. The transparent consent
transcription is [recorded on PR #5](https://github.com/phierhager/OptimizationDynamics/pull/5#issuecomment-7771398103).
Zenodo confirmed publication on 16 December 2026. A separate public download reproduced SHA-256
`8aaae5a8512ba5750660bfb582846fa4bddee4c08d42807dc23023d0da435df7`.
The archived theorem remains **unassessed as an originality classification**, with **low automated
novelty confidence**. Publication and attribution approval did not certify mathematical novelty.
