module
public import production_contract_full.BoundaryHolderVocabulary
public import FullPaperWeakDNSourceBridge
public import SourceBoundaryC2Holder
/-! Genuine finite atlas and localized boundary-value bridge.
The pure fields retain the actual whole-frontier cover, side and partition.
Reuses the attributed PDEAtlas trace geometry and source smooth atlas.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set SobolevSpace WeightedCalderon.CriticalRegularity
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def smoothBoundaryAtlasToNative {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : SmoothBoundaryAtlas D) :
    Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) where
  isOpen := D.carrier.isOpen
  bounded := D.bounded
  N := A.N
  chart := A.chart
  chart_contDiff i := (A.smooth i).of_le (by simp)
  chart_symm_contDiff i := (A.inverse_smooth i).of_le (by simp)
  chart_mem_iff_upper i x hx := by
    have hi : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
      apply Fin.ext
      simp [PDE.Common.lastIndex]
    simpa only [HalfSpace.upper,mem_setOf_eq,hi] using A.side i x hx
  chart_target_bounded := A.target_bounded
  interiorCutoff := A.interiorCutoff
  interiorCutoff_support := A.interior_support
  boundaryCutoff := A.boundaryCutoff
  boundaryCutoff_support := A.boundary_support
  cutoff_sum_eq_one := A.partition

def smoothBoundaryAtlasFromNative {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (hA : ∀ i,ContDiff ℝ ∞ (A.chart i))
    (hAi : ∀ i,ContDiff ℝ ∞ (A.chart i).symm) : SmoothBoundaryAtlas D where
  N := A.N
  chart := A.chart
  smooth := hA
  inverse_smooth := hAi
  side i x hx := by
    have hi : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
      apply Fin.ext
      simp [PDE.Common.lastIndex]
    simpa only [HalfSpace.upper,mem_setOf_eq,hi] using A.chart_mem_iff_upper i x hx
  target_bounded := A.chart_target_bounded
  interiorCutoff := A.interiorCutoff
  interior_support := A.interiorCutoff_support
  boundaryCutoff := A.boundaryCutoff
  boundary_support := A.boundaryCutoff_support
  partition := A.cutoff_sum_eq_one
  cover x hx := by
    letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
    exact Trace.C1.exists_chart_source_of_mem_frontier hx

theorem smoothBoundaryAtlasToNative_fromNative {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (hA : ∀ i,ContDiff ℝ ∞ (A.chart i))
    (hAi : ∀ i,ContDiff ℝ ∞ (A.chart i).symm) :
    smoothBoundaryAtlasToNative D (smoothBoundaryAtlasFromNative D A hA hAi)=A := by
  cases A
  rfl

def sourceSmoothBoundaryAtlas {m : ℕ} (D : SmoothBoundedDomain (m+1)) :
    SmoothBoundaryAtlas D :=
  smoothBoundaryAtlasFromNative D
    (WeightedCalderon.WeakProblem.sourceBoundarySmoothAtlas (toSourceDomain D))
    (WeightedCalderon.WeakProblem.source_boundary_atlas_forward_smooth (toSourceDomain D))
    (WeightedCalderon.WeakProblem.source_boundary_atlas_inverse_smooth (toSourceDomain D))

theorem smoothBoundaryAtlas_nonempty {m : ℕ} (D : SmoothBoundedDomain (m+1)) :
    Nonempty (SmoothBoundaryAtlas D) := ⟨sourceSmoothBoundaryAtlas D⟩

theorem boundaryFlatEmbedding_eq_native {m : ℕ} (y : Space m) :
    boundaryFlatEmbedding y=flatEmbedding y := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [boundaryFlatEmbedding,flatEmbedding_apply_last]
  · simp [boundaryFlatEmbedding,flatEmbedding_apply_castSucc]

theorem boundaryLocalizedCoordinate_eq_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) (i : Fin A.N) :
    boundaryLocalizedCoordinate D A f i=
      actualBoundaryLocalizedCoordinate (A := smoothBoundaryAtlasToNative D A) f i := by
  simp only [boundaryLocalizedCoordinate,actualBoundaryLocalizedCoordinate,
    Trace.C1.chartBoundaryParameterDomain,Trace.C1.chartBoundaryParametrization,
    boundaryFlatEmbedding_eq_native]
  rfl

theorem boundary_localized_coordinates_injective {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) :
    Function.Injective (fun f : frontier (D.carrier : Set (Space (m+1))) → ℝ =>
      fun i : Fin A.N => boundaryLocalizedCoordinate D A f i) := by
  intro f g h
  apply actual_boundary_localized_coordinates_injective
    (A := smoothBoundaryAtlasToNative D A)
  funext i
  simpa only [←boundaryLocalizedCoordinate_eq_native] using congrFun h i

theorem boundary_localized_coordinate_hasCompactSupport {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) (i : Fin A.N) :
    HasCompactSupport (boundaryLocalizedCoordinate D A f i) := by
  rw [boundaryLocalizedCoordinate_eq_native]
  exact actual_boundary_localized_coordinate_hasCompactSupport
    (A := smoothBoundaryAtlasToNative D A) f i

end PalomarPaper
