module
public import FullPaperBoundaryHNSobolevEquivalence
public import FullPaperBoundarySobolevMapPrimitives
public import ClassicalBoundaryOneSidedSobolevComparison
/-! Exact transport of the fixed-region one-sided estimate to the
Mathlib-only FULL boundary H^N weak-jet carrier. No input is shrunk
or multiplied by eta. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.BoundarySobolev
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1≤ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

theorem one_sided_boundary_HN_response_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (eta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (Gamma0 : Set (Space (m+1)))
    (hResponse : HasOneSidedBoundarySobolevResponse D A B Bbar eta Gamma0) :
    HasOneSidedBoundaryHNResponse D A B Bbar eta Gamma0 := by
  letI := smoothBoundaryAtlasToNative D A
  intro N
  obtain ⟨L,hLBound,hLAtlas,hL⟩ := hResponse N
  obtain ⟨e,he⟩ := exists_boundaryHN_source_equivalence D A N
  let R : BoundaryData (toSourceDomain D) (2:ℝ) →L[ℝ] BoundaryHN D A N :=
    e.toContinuousLinearMap.comp L
  obtain ⟨C,hC,hBound⟩ := exists_native_boundary_map_atlas_norm_bound D A R
  let S : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→BoundaryHN D A N :=
    fun f => R (boundaryH12NativeDatum D f)
  refine ⟨S,C,hC,native_boundary_map_is_H12_linear D R,hBound,?_⟩
  intro f hf hSupport g hg
  have hBase : boundaryHNBase D A N (S f)=
      boundaryIntegerBase m N (D.carrier : Set (Space (m+1)))
        (L (boundaryH12NativeDatum D f)) :=
    he (L (boundaryH12NativeDatum D f))
  change Integrable
      (fun x => boundaryHNBase D A N (S f) x*boundaryZeroExtension D g x)
        (boundarySurfaceMeasure D) ∧
    B f (cutoffBoundaryValue D eta.toFun g)-Bbar f (cutoffBoundaryValue D eta.toFun g)=
      ∫ x,boundaryHNBase D A N (S f) x*boundaryZeroExtension D g x
        ∂boundarySurfaceMeasure D
  rw [hBase]
  exact hL f hf hSupport g hg

end PalomarPaper
end
