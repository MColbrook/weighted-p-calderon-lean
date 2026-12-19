module

public import BoundaryFractional

/-!
# Normed fractional boundary data on the manuscript's actual smooth domains

The operational atlas in the generic boundary Banach graph is the atlas already
proved to exist from the manuscript's local smooth defining functions. The
physical image is exactly the actual Gagliardo boundary regularity condition,
and the bounded lifting has the actual original physical trace.
Author of this bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Genuine W^(1-1/p,p) Banach boundary data on the source domain; the chart
atlas is constructed from the source hypotheses, not assumed as an extra field. -/
abbrev BoundaryData (D : SmoothBoundedDomain (m + 1)) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :=
  letI := D.geometricAtlas
  BoundaryFractional.Space (Ω := (D.carrier : Set (Space (m + 1)))) p

/-- The actual physical Lp surface value, as a bounded linear map. -/
def boundaryValue (D : SmoothBoundedDomain (m + 1)) :
    BoundaryData D p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  letI := D.geometricAtlas
  BoundaryFractional.physicalValue p

/-- The physical value uniquely determines a fractional boundary datum. -/
theorem boundaryValue_injective (D : SmoothBoundedDomain (m + 1)) :
    Function.Injective (boundaryValue (p := p) D) := by
  letI := D.geometricAtlas
  exact BoundaryFractional.physicalValue_injective p

/-- The normed boundary graph covers exactly all of the original actual
geometric fractional boundary data. -/
theorem mem_range_boundaryValue_iff (D : SmoothBoundedDomain (m + 1))
    (f : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1))))) :
    f ∈ Set.range (boundaryValue (p := p) D) ↔ HasFractionalBoundaryRegularity D f := by
  letI := D.geometricAtlas
  exact BoundaryFractional.mem_range_physicalValue_iff p f

/-- Every normed boundary datum has the original Gagliardo regularity. -/
theorem boundaryValue_regular (D : SmoothBoundedDomain (m + 1)) (F : BoundaryData D p) :
    HasFractionalBoundaryRegularity D (boundaryValue D F) :=
  (mem_range_boundaryValue_iff D _).mp ⟨F, rfl⟩

/-- A genuine bounded linear extension from the fractional boundary Banach
space to the actual interior Sobolev graph. -/
def boundaryLifting (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) :
    BoundaryData D p →L[ℝ]
      WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) (D.carrier : Set (Space (m + 1))) :=
  letI := D.geometricAtlas
  BoundaryFractional.lift p hp

/-- Its actual weak representative has exactly the original physical trace. -/
theorem geometricTrace_boundaryLifting (D : SmoothBoundedDomain (m + 1))
    (hp : 1 < p) (F : BoundaryData D p) :
    geometricTrace D (atlasSobolev_memW1p (boundaryLifting D hp F)) = boundaryValue D F := by
  letI := D.geometricAtlas
  change SobolevSpace.Trace.C1.traceLp p
    (atlasSobolev_memW1p (boundaryLifting D hp F)).toAtlasSobolev = _
  rw [atlasSobolev_roundTrip]
  exact BoundaryFractional.trace_lift p hp F

end WeightedCalderon.WeakProblem
