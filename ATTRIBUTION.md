# Attribution and source provenance

Matthew J. Colbrook is the author of this formalization and the [source paper](https://doi.org/10.5281/zenodo.24017133). He checked the Lean statements against the paper. OpenAI Codex generated substantial Lean proofs, adapters and documentation. Separate AI agents reviewed the statements, proofs and exposition as described in [formalization.yaml](formalization.yaml).

The [MIT license](LICENSE) covers the project's original contributions. Reused code retains the licenses and notices described below. The manuscript is cited separately.

## Reused libraries

| Source | Pinned revision | Credit and terms |
| --- | --- | --- |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Mathlib contributors (Apache-2.0). Calculus, real powers, integration, Sobolev and Hilbert-space infrastructure, and proof-producing tactics are reused. |
| EllipticPDE | `216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`, `lean/` | Alejandro Jose Soto Franco and Kobe Marshall-Stevens, [Apache-2.0](vendor/EllipticPDE/LICENSE), with the separate [harfe MIT fixed-point notice](vendor/EllipticPDE/LICENSE-fixed-point-theorems). The 262 library source files are copied unchanged into [a contained package](vendor/EllipticPDE/README.md). |
| PDEAtlas selected ports | `5667695a5658fd715b2b0066e961f33fe056b258` | PDEAtlas Team, [Apache-2.0](vendor/PDEAtlas/LICENSE) and [NOTICE](vendor/PDEAtlas/NOTICE). There are 963 selected `ports/PDE/` files. The 42 modules excepted by that NOTICE are absent from this selection. |
| OpenAI Calderón formal proof release | `606ebcb3305a1780744151f8455e6ab81243e8fc` | Cătălin I. Cârstea and Lauri Oksanen, [BSD-3-Clause](vendor/OpenAICalderon/LICENSE), subject to the retained embedded notices. The `ports/Proof/` tree contains 1,374 selected files and one project compatibility module. |

The OpenAI Calderón release includes Tau Ceti contributions under Apache-2.0 and adaptations of the Conformal Poisson formalization by Cătălin I. Cârstea, Tony Liimatainen, Yi-Hsuan Lin and William Trad under BSD-3-Clause. Its retained [third-party notices](vendor/OpenAICalderon/THIRD_PARTY_NOTICES.md), [Tau Ceti license](ports/licenses/OpenAICalderon/TauCeti-Apache-2.0.txt) and [Conformal Poisson license](ports/licenses/OpenAICalderon/ConformalPoisson-BSD-3-Clause.txt) preserve those credits. The Tau Ceti Bochner integral source also retains its AINTLIB LeanModularForms attribution. Per-file author and copyright headers remain in the copied Lean files.

The manuscript credits Wolff and Salo–Zhong for the oscillatory profile, Lin–Lin for the rank-one conformality argument, and the cited OpenAI work for local continuation. These mathematical citations are distinct from attribution for the Lean source code.

## Port index and adaptations

[ports/SOURCES.tsv](ports/SOURCES.tsv) lists 2,338 modules with their repository paths and SHA-256 checksums. The table records source revisions, upstream paths, available upstream hashes, change status and license information. The [operator derivative lemma](ports/Proof/PortCompatibility/OperatorDerivative.lean) is a project contribution in the port tree. It uses the Mathlib chain rule to bound postcomposition.

The [upstream checksum list](vendor/OpenAICalderon/docs/provenance/checked-sources.json) has records for 1,339 of the selected files. Of these, 1,306 match the recorded checksum and 33 differ. No upstream byte comparison is claimed for the 35 other selected OpenAI files or the 963 PDEAtlas files.

Porting work includes compatibility with Lean 4.35.0 and the pinned Mathlib APIs. In the PDEAtlas material, calculus, integral and ring proofs replace calls to external computer algebra. The [scalar multiplier](Analysis/BoundedScalarLpMultiplier.lean) adapts the Hölder argument in the PDEAtlas modulation estimates. The elliptic and continuation arguments use the Sobolev, trace, Green kernel and unique continuation results credited in the corresponding source headers.

The retained [Conformal Poisson adoption ledger](vendor/OpenAICalderon/docs/provenance/conformal-poisson-adoptions.json) and [source lock](vendor/OpenAICalderon/docs/provenance/conformal-poisson-source-lock.json) record earlier source locations, revisions, licenses and adaptations. The original notices refer to files in the corresponding upstream snapshots. Here the selected Lean modules appear under [ports](ports/) and their license texts and source records under [vendor](vendor/).
