module
public import production_contract_full.FractionalBoundaryVocabulary
public import FullPaperBoundaryAtlasSourceBridge
public import GeometricBoundaryData
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.AtlasIndependence
/-! Full physical H^(1/2) interoperability, including rough boundary data.
The arbitrary-atlas condition is equivalent to the actual complete native
Gagliardo boundary space by genuine atlas-independent trace and lifting.
No extension, trace compatibility, or density certificate is an input.
Codex AI; PDEAtlas fractional trace and atlas independence,
and the attributed physical boundary graph, are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Trace.C1
open scoped ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem boundarySurfaceMeasure_eq_source {n : ℕ} (D : SmoothBoundedDomain n) :
    boundarySurfaceMeasure D = surfaceMeasure (D.carrier : Set (Space n)) := rfl

theorem localH12Difference_eq_source {m : ℕ} (f : Space m → ℝ) :
    localH12Difference f =
      SobolevSpace.Fractional.diffQuot m (1-1/(2 : ℝ)) f (p := (2 : ENNReal)) := by
  funext z
  simp only [localH12Difference,SobolevSpace.Fractional.diffQuot,ENNReal.toReal_ofNat,smul_eq_mul]

theorem memLocalH12_iff_source {m : ℕ} (f : Space m → ℝ) :
    MemLocalH12 f ↔ SobolevSpace.Fractional.MemGagliardo m (1-1/(2 : ℝ)) univ f
      (p := ENNReal.ofReal (2 : ℝ)) := by
  have h22 : ENNReal.ofReal (2 : ℝ)=(2 : ENNReal) := by norm_num
  simp only [MemLocalH12,SobolevSpace.Fractional.MemGagliardo,SobolevSpace.Fractional.gagliardoProductMeasure,
    Measure.restrict_univ,h22,localH12Difference_eq_source]

theorem boundary_localized_coordinate_of_Lp_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (F : Lp ℝ (ENNReal.ofReal (2 : ℝ)) (boundarySurfaceMeasure D))
    (hF : (F : Space (m+1) → ℝ) =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f)
    (i : Fin A.N) :
    letI := smoothBoundaryAtlasToNative D A
    (Fractional.localizedBoundaryCoordinates (ENNReal.ofReal (2 : ℝ)) i F : Space m → ℝ)
      =ᵐ[volume] boundaryLocalizedCoordinate D A f i := by
  letI := smoothBoundaryAtlasToNative D A
  let P0 : Space m → Space (m+1) := chartBoundaryParametrization (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := smoothBoundaryAtlasToNative D A) i
  let S0 : Set (Space m) := chartBoundaryParameterDomain (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := smoothBoundaryAtlasToNative D A) i
  have hMeas : MeasurableSet S0 := (isOpen_chartBoundaryParameterDomain (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := smoothBoundaryAtlasToNative D A) i).measurableSet
  have hRead := Fractional.localizedBoundaryCoordinates_apply_ae
    (ENNReal.ofReal (2 : ℝ)) i F
  have hRef := (chartBoundaryReferenceMeasure_absolutelyContinuous_surfaceMeasure i).ae_eq hF
  have hParam := (Fractional.measurePreserving_chartBoundaryParametrization
    (m := m) (Ω := (D.carrier : Set (Space (m+1))))
    (hΩ := smoothBoundaryAtlasToNative D A) i).quasiMeasurePreserving.ae hRef
  have hEq : S0.indicator
      (fun y => (A.boundaryCutoff i).toFun (P0 y) *
        F (P0 y)) =ᵐ[volume]
      S0.indicator
      (fun y => (A.boundaryCutoff i).toFun (P0 y) *
        boundaryZeroExtension D f (P0 y)) := by
    apply (ae_eq_restrict_iff_indicator_ae_eq
      hMeas).mp
    filter_upwards [hParam] with y hy
    rw [hy]
  have hRaw : S0.indicator
      (fun y => (A.boundaryCutoff i).toFun (P0 y) *
        boundaryZeroExtension D f (P0 y)) =
      boundaryLocalizedCoordinate D A f i := by
    simp only [boundaryLocalizedCoordinate,chartBoundaryParameterDomain,
      chartBoundaryParametrization,boundaryFlatEmbedding_eq_native]
    rfl
  exact (hRead.trans hEq).trans (.of_forall (congrFun hRaw))

theorem nativeBoundaryValue_range_iff_atlas_H12 {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (F : Lp ℝ (ENNReal.ofReal (2 : ℝ)) (boundarySurfaceMeasure D)) :
    F∈Set.range (WeakProblem.boundaryValue (p := (2 : ℝ)) (toSourceDomain D)) ↔
      letI := smoothBoundaryAtlasToNative D A
      ∀ i : Fin A.N,SobolevSpace.Fractional.MemGagliardo m (1-1/(2 : ℝ)) univ
        (Fractional.localizedBoundaryCoordinates (ENNReal.ofReal (2 : ℝ)) i F : Space m → ℝ)
        (p := ENNReal.ofReal (2 : ℝ)) := by
  let Ds := toSourceDomain D
  let AA := smoothBoundaryAtlasToNative D A
  calc
    _ ↔ F∈Set.range (traceLp (hΩ := Ds.geometricAtlas) (2 : ℝ)) :=
      (WeakProblem.mem_range_boundaryValue_iff Ds F).trans
        (Fractional.FiniteExponent.mem_range_traceLp_iff
          (hΩ := Ds.geometricAtlas) (2 : ℝ) (by norm_num) F).symm
    _ ↔ F∈Set.range (traceLp (hΩ := AA) (2 : ℝ)) := by
      exact Iff.of_eq (congrArg (fun T => F∈Set.range (T : _ → _))
        (congrArg DFunLike.coe (traceLp_eq_of_atlases Ds.geometricAtlas AA (2 : ℝ))))
    _ ↔ _ := Fractional.FiniteExponent.mem_range_traceLp_iff
      (hΩ := AA) (2 : ℝ) (by norm_num) F

theorem memBoundaryH12_iff_exists_native_boundaryDatum {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    MemBoundaryH12 D f ↔
      ∃ F : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ),
        (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1) → ℝ)
          =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
  constructor
  · intro hf
    have hMem : MemLp (boundaryZeroExtension D f) (ENNReal.ofReal (2 : ℝ))
        (boundarySurfaceMeasure D) := by simpa using hf.1
    let F := hMem.toLp (boundaryZeroExtension D f)
    have hAE : (F : Space (m+1) → ℝ) =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D f := hMem.coeFn_toLp
    let A := sourceSmoothBoundaryAtlas D
    have hRange := (nativeBoundaryValue_range_iff_atlas_H12 D A F).mpr
      (fun i => ((memLocalH12_iff_source _).mp (hf.2 A i)).congr_ae
        (by simpa only [Measure.restrict_univ] using
          (boundary_localized_coordinate_of_Lp_ae D A f F hAE i).symm))
    obtain ⟨Φ,hΦ⟩ := hRange
    exact ⟨Φ,by simpa only [hΦ] using hAE⟩
  · rintro ⟨F,hF⟩
    have hMem : MemLp (boundaryZeroExtension D f) (ENNReal.ofReal (2 : ℝ))
        (boundarySurfaceMeasure D) :=
      (memLp_congr_ae hF).mp (Lp.memLp (WeakProblem.boundaryValue (toSourceDomain D) F))
    refine ⟨by simpa using hMem,?_⟩
    intro A i
    have hRange := (nativeBoundaryValue_range_iff_atlas_H12 D A
      (WeakProblem.boundaryValue (toSourceDomain D) F)).mp ⟨F,rfl⟩
    apply (memLocalH12_iff_source _).mpr
    apply (hRange i).congr_ae
    simpa only [Measure.restrict_univ] using
      boundary_localized_coordinate_of_Lp_ae D A f
        (WeakProblem.boundaryValue (toSourceDomain D) F) hF i

end PalomarPaper
end
