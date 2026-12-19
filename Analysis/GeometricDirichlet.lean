module

public import GeometricTrace
public import PDEAtlasRepresentatives
public import WeakDirichletWellposed
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Fractional.FiniteExponent.Range

/-!
# The actual weak Dirichlet problem for all geometric fractional boundary data

For every real p>1, every manuscript smooth bounded connected domain in
dimension at least two, every smooth positive weight near its closure, and
every actual W^(1-1/p,p) boundary datum, an actual weak weighted p-harmonic
solution exists and is unique a.e. in both value and gradient.

Fractional boundary regularity is the actual localized Gagliardo condition on
the physical Lp surface datum. Its bounded lifting is a proved PDEAtlas
theorem, not an assumed extension property. The atlas itself was constructed
from the manuscript's actual local smooth defining functions. The two genuine
Sobolev and zero-trace model identifications are proved in imported modules.

Reused trace/lifting proofs: PDEAtlas Team, Apache-2.0, immutable commit
`5667695a5658fd715b2b0066e961f33fe056b258`, ported and kernel-checked at the
project's frozen Lean 4.35.0 / Mathlib pin. The actual weighted variational
existence and uniqueness proofs are in this project's weak-forward modules.
Author of the new bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual fractional regularity of physical boundary data, using localized
Gagliardo integrals of order 1-1/p on the constructed boundary charts. The
partition and extension by zero are those in the proved trace-range theorem. -/
def HasFractionalBoundaryRegularity (D : SmoothBoundedDomain (m + 1))
    (f : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1))))) : Prop :=
  letI atlas := D.geometricAtlas
  ∀ i : Fin atlas.N, SobolevSpace.Fractional.MemGagliardo m (1 - 1 / p) univ
    (SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i f :
      Space m → ℝ) (p := ENNReal.ofReal p)

/-- Every actual geometric fractional boundary datum has an actual MemW1p
extension; the extension property is proved by the bounded trace lifting. -/
theorem exists_extension_of_fractionalBoundary
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1)))))
    (hf : HasFractionalBoundaryRegularity D f) :
    ∃ (u₀ : Space (m + 1) → ℝ) (g₀ : Space (m + 1) → Space (m + 1))
      (h₀ : MemW1p D.carrier p u₀ g₀), geometricTrace D h₀ = f := by
  letI := D.geometricAtlas
  obtain ⟨U, hU⟩ :=
    (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp f).mpr hf
  refine ⟨atlasValue U, atlasGradient U, atlasSobolev_memW1p U, ?_⟩
  change SobolevSpace.Trace.C1.traceLp p (atlasSobolev_memW1p U).toAtlasSobolev = f
  rw [atlasSobolev_roundTrip]
  exact hU

/-- The complete actual forward weak Dirichlet theorem with the manuscript's
geometric domain, weight, exponent, and fractional boundary data. The Fact
instance merely expresses p≥1 and is implied by the explicit hypothesis p>1. -/
theorem exists_unique_weakDirichlet_geometric
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1)))))
    (hf : HasFractionalBoundaryRegularity D f) :
    ∃ (u : Space (m + 1) → ℝ) (g : Space (m + 1) → Space (m + 1))
      (hu : IsWeakSolution D.carrier p γ u g),
      geometricTrace D hu.2.1 = f ∧
      ∀ (v : Space (m + 1) → ℝ) (h : Space (m + 1) → Space (m + 1))
        (hv : IsWeakSolution D.carrier p γ v h),
        geometricTrace D hv.2.1 = f →
          u =ᵐ[domainMeasure D.carrier] v ∧ g =ᵐ[domainMeasure D.carrier] h := by
  obtain ⟨u₀, g₀, h₀, hf₀⟩ := exists_extension_of_fractionalBoundary D hp f hf
  obtain ⟨u, g, hu, htrace, hunique⟩ :=
    exists_unique_weakDirichlet_of_smoothWeight D hn p hp γ hγ u₀ g₀ h₀
  refine ⟨u, g, hu, ?_, ?_⟩
  · exact ((geometricTrace_eq_iff_sameTrace D hu.2.1 h₀).mpr htrace).trans hf₀
  · intro v h hv hvtrace
    apply hunique v h hv
    exact (geometricTrace_eq_iff_sameTrace D hv.2.1 h₀).mp (hvtrace.trans hf₀.symm)

end WeightedCalderon.WeakProblem
