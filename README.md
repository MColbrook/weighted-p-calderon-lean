# Global uniqueness for the weighted p-Calderón problem in Lean 4

**Matthew J. Colbrook** · [Paper](https://doi.org/10.5281/zenodo.24017133) · [Mathematical guide](RESULTS.md) · [Lean statements](PalomarWeightedCalderon/Challenge.lean) · [Proofs](PalomarWeightedCalderon/Solution.lean)

Can boundary measurements determine the weight in a nonlinear conductivity equation? For a fixed known exponent $1 < p < \infty$ with $p \ne 2$, the answer is **yes in dimensions three and higher** for smooth positive weights on the closure of a smooth, bounded, connected domain.

$$
\operatorname{div}\!\left(\gamma |\nabla u|^{p-2}\nabla u\right)=0,
\qquad
\Lambda_{\gamma_1,p}=\Lambda_{\gamma_2,p}
\quad\Longrightarrow\quad
\gamma_1=\gamma_2 \text{ on } \overline{\Omega}.
$$

The data here are the full weak Dirichlet-to-Neumann (DN) map. Lean represents boundary data by Sobolev extensions and identifies extensions whose difference has zero trace. The statement tests every admissible datum and every Sobolev test function.

## What the formalization proves

The proof constructs a smooth real solution with nonvanishing gradient near any prescribed compact subset of the region where the weight is smooth and positive. This construction works for $n \ge 2$ and **every** $p>1$, including $p=2$. It provides the background solution used in the inverse problem.

Under the uniqueness assumptions above, one common smooth boundary datum suffices if its nonlinear flux and full second-variation form agree for the two weights and the first solution has continuous nowhere-zero gradient on the closure. The second solution may have interior critical points.

For $0<\alpha<1$, take a nonempty class of smooth positive weights compact in the big $C^{1,\alpha}$ topology under the same domain, dimension and exponent assumptions. A fixed finite family of full DN germs determines the weight within this class. Equality of germs means agreement of the maps on an open neighbourhood of each selected datum in the big $C^{2,\alpha}$ topology.

### From the equation to uniqueness

The [result index](RESULTS.md#named-result-map) pairs all 17 named results with their Lean declarations. Several results split into separate assertions. Two further declarations give quantitative estimates for the nonlinear correction, bringing the [Comparator selection](comparator.json) to **26 theorems**.

| Part of the paper | What the Lean statements establish |
| --- | --- |
| §2 · Linearization | For the variations in [Theorem 2.1](RESULTS.md#named-result-map), the two-sided second variation of the reduced energy is a minimum over the admissible class, even with interior critical points. In a regular collar, localizing both arguments by the same cutoff gives agreement with a smooth elliptic model up to a smooth kernel. Full symbols agree where the cutoff is identically one. |
| §3 · Oscillatory solutions | Two weighted moments characterize cell solvability for smooth forcing with the profile period. For fixed amplitude and phase satisfying the transport equation, weighted orthogonality gives a unique periodic cell solution. All three fields can be constructed together locally. The estimates cover finite approximations, a family of conjugated right inverses and a quadratic composition bound in the same $H^m$ order as the vector inputs. |
| §3 · Correction | Under the operator norm, smallness and quadratic difference assumptions, the correction map preserves the stated ball and contracts distances by a factor of at most $1/2$. For sufficiently small $h>0$, the [construction](RESULTS.md#quantitative-correction-endpoints) gives a globally $C^2$ correction and a smooth physical solution on the open domain. Its physical gradient has norm greater than $e^{y_0/h}/(8h)$ on the transformed closure. |
| §4 · Green kernels | The global weighted form gives source solutions and Green kernels on accessible regular components. For $n\ge3$, $p>1$, $p\ne2$, a common full weighted variational boundary form and matching inward normal metric jets give a common exterior collar and a full coupled source operator for each background. For corresponding exterior loads, the exterior solution components agree. The Green kernels agree at corresponding exterior point pairs off the diagonal. The background fields must be continuous on the closure, nonzero on the whole boundary and smooth on their respective accessible regular regions, as detailed in the [guide](RESULTS.md#named-result-map). |
| §5 · Continuation | For $n\ge2$ the local Green kernel satisfies exact identities under every positive dilation. For $n\ge3$ the rescaled kernel and its derivatives through each fixed order are uniformly bounded on bounded sets separated from the diagonal for sufficiently small positive dilations. Pole spanning uses the connected ambient set and common nested balls in the [guide](RESULTS.md#named-result-map). In common harmonic coordinates for $n\ge3$, agreement of the metrics and local Green kernels on the known side gives local metric continuation across the smooth interface. |
| §6 · Recovery | The boundary and overlap rigidity lemmas remove a given smooth map satisfying the linearized-metric pullback identity, under the boundary or overlap hypotheses in the [guide](RESULTS.md#named-result-map). The one-background result yields global uniqueness, and a compactness argument gives the finite family of germs. |

In dimension one, the full DN map depends only on the resistance integral. The distinct weights $e^t$ and $e^{1-t}$ on the unit interval give the same map for every $p>1$. This [additional theorem](PalomarWeightedCalderon/Interval.lean) is imported by the solution and covered by the axiom report. It is outside the 26-theorem Comparator selection.

## Building and inspecting the proof

Use the [pinned toolchain](lean-toolchain), Lean 4.35.0 with Lake 5.0.0-src+eb6cafb, and the committed [manifest](lake-manifest.json). The manifest locks Mathlib and its transitive dependencies. EllipticPDE is a [contained dependency](vendor/EllipticPDE/README.md) copied from its recorded upstream revision. Run these commands from the repository root with Lean and Lake managed by elan.

```sh
lean --version
lake --version
lake exe cache get
lake build PalomarWeightedCalderon.Solution
lake env lean PalomarWeightedCalderon/AxiomReport.lean
```

The cache command retrieves compiled Mathlib artifacts. The first build also needs the pinned source dependencies. The [axiom report](PalomarWeightedCalderon/AxiomReport.lean) prints recursive dependencies on axioms for 596 declarations, including definitions and intermediate lemmas. The permitted set is `propext`, `Classical.choice` and `Quot.sound`. Numerical bounds use exact inequalities and proof-producing tactics such as `norm_num`, `ring` and `nlinarith`.

For example, [the vector estimate](Analysis/ActualVectorSobolevInverseDilation.lean) controls the square root of a finite sum of squares, including the zero-dimensional case. [The correction estimate](Analysis/ActualLiteralConjugatedCorrectionBallBehavior.lean) proves the factor $1/2$ and invariance of the specified ball. The proof uses no floating-point certificates or native execution oracle.

### Checking the statement separately

[Challenge.lean](PalomarWeightedCalderon/Challenge.lean) imports only Mathlib. Its 26 deliberate `by sorry` placeholders mark the obligations for Lean Comparator. [Solution.lean](PalomarWeightedCalderon/Solution.lean) proves those obligations without importing the Challenge. The two files declare the same public names and should be checked separately.

```sh
lake build +PalomarWeightedCalderon.Challenge:olean
```

This build checks that the statement file elaborates. A separate Comparator run uses [comparator.json](comparator.json) to check the selected declarations against an independently compiled Challenge. The [Palomar metadata](formalization.yaml) records the correspondence with the paper.

[AllPaperClaims.lean](PalomarWeightedCalderon/AllPaperClaims.lean) connects the public theorems to the proofs in [Analysis](Analysis/) and the [ported libraries](ports/). The solution defines the mathematical vocabulary independently of the Challenge. Some definition modules use Lean elaborator commands to reuse auxiliary proofs with the same names as in the compact statement. These commands check the source module and permitted axioms of the auxiliary lemmas. The resulting proof terms are subject to kernel checking.

## Authorship and sources

Matthew J. Colbrook wrote the [paper](https://doi.org/10.5281/zenodo.24017133) and checked the Lean statements against it. OpenAI Codex generated substantial parts of the formalization, including proofs and library adaptations. Separate AI agents reviewed statement fidelity, proofs and clarity. These reviews shared parts of the development history. The human check concerned the statements. No independent human peer review of the Lean proofs is claimed.

The development uses Mathlib and EllipticPDE and adapts selected PDEAtlas and OpenAI Calderón proofs. [Attribution](ATTRIBUTION.md) explains their roles and gives the pinned revisions, credits and licenses. Original contributions are released under the [MIT license](LICENSE). Third-party terms apply to the corresponding sources.

The formal claims concern the mathematical results. Novelty, priority, bibliographic claims and physical modelling assumptions are outside the scope of the verification.
