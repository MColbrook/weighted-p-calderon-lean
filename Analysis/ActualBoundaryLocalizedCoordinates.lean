module
public import SmoothPhysicalAtlas
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Fractional.Coordinates
public import PDE.Spaces.Sobolev.Boundary.Atlas.Cutoffs
import Mathlib.Tactic
/-! Literal localized coordinates of ALL real boundary functions in the genuine
finite physical trace atlas. The coordinates include exactly one actual boundary
partition factor and are extended by zero outside the true parameter domain.
Their compact support and injectivity follow from the constructed atlas, not a
supplied cover. Codex AI. The actual chart geometry,
derived cutoffs and boundary partition proofs of PDEAtlas Team, Apache-2.0,
are reused; these are the pointwise counterparts of localizedBoundaryCoordinates. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def actualBoundaryZeroExtension (f : frontier Ω → ℝ) (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ := by
  classical
  exact if hx : x ∈ frontier Ω then f ⟨x,hx⟩ else 0

def actualBoundaryLocalizedCoordinate (f : frontier Ω → ℝ) (i : Fin A.N) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  (chartBoundaryParameterDomain (Ω := Ω) i).indicator
    (fun y => (A.boundaryCutoff i).toFun (chartBoundaryParametrization i y) *
      actualBoundaryZeroExtension f (chartBoundaryParametrization i y))

theorem actual_boundary_localized_coordinate_affine
    (f h : frontier Ω → ℝ) (t : ℝ) (i : Fin A.N) :
    actualBoundaryLocalizedCoordinate (f+t • h) i=
      actualBoundaryLocalizedCoordinate f i+t • actualBoundaryLocalizedCoordinate h i := by
  classical
  funext y
  by_cases hy : y ∈ chartBoundaryParameterDomain (Ω := Ω) i
  · have hp : chartBoundaryParametrization (Ω := Ω) i y ∈ frontier Ω :=
      ((image_chartBoundaryParametrization i).subset (mem_image_of_mem _ hy)).2
    simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hy,
      actualBoundaryZeroExtension,dif_pos hp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · simp only [actualBoundaryLocalizedCoordinate,indicator_of_notMem hy,
      Pi.add_apply,Pi.smul_apply,smul_zero,add_zero]

theorem actual_boundary_localized_coordinate_on_source
    (f : frontier Ω → ℝ) (i : Fin A.N) (P : frontier Ω)
    (hP : (P : EuclideanSpace ℝ (Fin (m+1))) ∈ (A.chart i).source) :
    actualBoundaryLocalizedCoordinate f i (flatProjection (A.chart i P))=
      (A.boundaryCutoff i).toFun P*f P := by
  have hflat : flatEmbedding (flatProjection (A.chart i P))=A.chart i P := by
    apply flatEmbedding_flatProjection_of_last_eq_zero
    have h := (chart_mem_boundary_iff (n := m+1) (Ω := Ω) i hP).mpr P.2
    have hi : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
      apply Fin.ext
      simp [PDE.Common.lastIndex]
    simpa only [HalfSpace.boundary,mem_setOf_eq,hi] using h
  have hy : flatProjection (A.chart i P) ∈ chartBoundaryParameterDomain (Ω := Ω) i := by
    change flatEmbedding (flatProjection (A.chart i P)) ∈ (A.chart i).target
    rw [hflat]
    exact (A.chart i).map_source hP
  have hInv : chartBoundaryParametrization (Ω := Ω) i
      (flatProjection (A.chart i P))=P := by
    change (A.chart i).symm (flatEmbedding (flatProjection (A.chart i P)))=P
    rw [hflat,(A.chart i).left_inv hP]
  unfold actualBoundaryLocalizedCoordinate
  rw [indicator_of_mem hy,hInv]
  simp only [actualBoundaryZeroExtension,dif_pos P.2]

theorem actual_boundary_localized_coordinates_injective :
    Function.Injective (fun f : frontier Ω → ℝ =>
      fun i : Fin A.N => actualBoundaryLocalizedCoordinate f i) := by
  intro f h he
  funext P
  have hEach (i : Fin A.N) :
      (A.boundaryCutoff i).toFun P*f P=(A.boundaryCutoff i).toFun P*h P := by
    by_cases hP : (P : EuclideanSpace ℝ (Fin (m+1))) ∈ (A.chart i).source
    · have hx := congrArg (fun q => q i (flatProjection (A.chart i P))) he
      simpa only [actual_boundary_localized_coordinate_on_source f i P hP,
        actual_boundary_localized_coordinate_on_source h i P hP] using hx
    · have hz : (A.boundaryCutoff i).toFun P=0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hP (A.boundaryCutoff_support i hx))
      rw [hz,zero_mul,zero_mul]
  have hSum : (∑ i : Fin A.N,(A.boundaryCutoff i).toFun P*f P)=
      ∑ i : Fin A.N,(A.boundaryCutoff i).toFun P*h P :=
    Finset.sum_congr rfl (fun i _ => hEach i)
  simpa only [←Finset.sum_mul,sum_boundary_partition_eq_one P.2,one_mul] using hSum

theorem actual_boundary_localized_coordinate_hasCompactSupport
    (f : frontier Ω → ℝ) (i : Fin A.N) :
    HasCompactSupport (actualBoundaryLocalizedCoordinate f i) := by
  let K := flatProjection '' boundarySupportInTarget (n := m+1) (Ω := Ω) i
  have hK : IsCompact K :=
    (isCompact_boundarySupportInTarget (n := m+1) (Ω := Ω) i).image
      (flatProjectionContinuousLinearMap (n := m)).continuous
  have hSupp : Function.support (actualBoundaryLocalizedCoordinate f i) ⊆ K := by
    intro y hy
    have hyD : y ∈ chartBoundaryParameterDomain (Ω := Ω) i := by
      by_contra hn
      exact hy (by simp only [actualBoundaryLocalizedCoordinate,indicator_of_notMem hn])
    have hβ : (A.boundaryCutoff i).toFun (chartBoundaryParametrization (Ω := Ω) i y)≠0 := by
      intro hz
      exact hy (by simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hyD,hz,zero_mul])
    have hInv : A.chart i (chartBoundaryParametrization (Ω := Ω) i y)=flatEmbedding y :=
      (A.chart i).right_inv hyD
    refine ⟨flatEmbedding y,?_,by simp⟩
    exact ⟨chartBoundaryParametrization (Ω := Ω) i y,subset_tsupport _ hβ,hInv⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hSupp hK.isClosed)

end WeightedCalderon.CriticalRegularity
