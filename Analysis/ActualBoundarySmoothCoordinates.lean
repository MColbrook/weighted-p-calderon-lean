module
public import ActualBoundaryCoordinateLift
public import ActualBoundaryC2HolderTopology
public import SmoothCompactHolderBounds
import Mathlib.Tactic
/-! ALL smooth real boundary functions in the genuine finite trace atlas.
Their actual localized coordinates are smooth; the fixed linear lift preserves
this and constructs a compact ambient smooth realization. Conversely every
ambient smooth restriction has these same smooth coordinates. Every such
direction belongs to the FULL boundary C2,alpha space. No density/completion
of smooth functions is used. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def ActualSmoothBoundaryFunction (f : frontier Ω → ℝ) : Prop :=
  ∀ i : Fin A.N,ContDiff ℝ ∞ (actualBoundaryLocalizedCoordinate f i)

theorem actual_boundary_localized_ambient_restriction
    (H : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (i : Fin A.N) :
    actualBoundaryLocalizedCoordinate (fun x : frontier Ω => H x) i=
      fun y => (targetSupportCutoff (n := m+1) (Ω := Ω) i).toFun (flatEmbedding y) *
        ((A.boundaryCutoff i).toFun (chartBoundaryParametrization i y) *
          H (chartBoundaryParametrization i y)) := by
  classical
  funext y
  by_cases hy : y ∈ chartBoundaryParameterDomain (Ω := Ω) i
  · have hp : chartBoundaryParametrization (Ω := Ω) i y ∈ frontier Ω :=
      ((image_chartBoundaryParametrization i).subset (mem_image_of_mem _ hy)).2
    by_cases hβ : (A.boundaryCutoff i).toFun (chartBoundaryParametrization (Ω := Ω) i y)=0
    · simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hy,hβ,zero_mul,mul_zero]
    · have hη : (targetSupportCutoff (n := m+1) (Ω := Ω) i).toFun (flatEmbedding y)=1 :=
        targetSupportCutoff_eq_one_on_boundarySupportInTarget (n := m+1) (Ω := Ω) i _
          ⟨chartBoundaryParametrization (Ω := Ω) i y,subset_tsupport _ hβ,
            (A.chart i).right_inv hy⟩
      simp only [actualBoundaryLocalizedCoordinate,indicator_of_mem hy,
        actualBoundaryZeroExtension,dif_pos hp,hη,one_mul]
  · have hη : (targetSupportCutoff (n := m+1) (Ω := Ω) i).toFun (flatEmbedding y)=0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hy
        (tsupport_targetSupportCutoff_subset_target (n := m+1) (Ω := Ω) i hx))
    simp only [actualBoundaryLocalizedCoordinate,indicator_of_notMem hy,hη,zero_mul]

theorem actual_smooth_boundary_function_of_ambient
    (heInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (H : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hH : ContDiff ℝ ∞ H) :
    ActualSmoothBoundaryFunction (Ω := Ω) (fun x : frontier Ω => H x) := by
  intro i
  rw [actual_boundary_localized_ambient_restriction]
  have hφ := WeightedCalderon.GreenSource.smooth_chartBoundaryParametrization i (heInv i)
  exact ((targetSupportCutoff (n := m+1) (Ω := Ω) i).contDiff.comp
    (flatEmbeddingContinuousLinearMap (n := m)).contDiff).mul
      (((A.boundaryCutoff i).contDiff.comp hφ).mul (hH.comp hφ))

theorem actual_smooth_boundary_iff_compact_ambient
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (heInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (f : frontier Ω → ℝ) :
    ActualSmoothBoundaryFunction (Ω := Ω) f ↔
      ∃ H : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ ∀ P : frontier Ω,H P=f P := by
  constructor
  · intro hf
    exact ⟨actualBoundaryCoordinateLift f,
      actual_boundary_coordinate_lift_contDiff ∞ le_rfl he f hf,
      actual_boundary_coordinate_lift_hasCompactSupport f,
      actual_boundary_coordinate_lift_restrict f⟩
  · rintro ⟨H,hH,_hComp,hEq⟩
    have hfEq : (fun P : frontier Ω => H P)=f := funext hEq
    rw [←hfEq]
    exact actual_smooth_boundary_function_of_ambient heInv H hH

theorem actual_smooth_boundary_mem_actual_C2_holder
    (a : ℝ≥0) (ha : a ≤ 1) (f : frontier Ω → ℝ)
    (hf : ActualSmoothBoundaryFunction (Ω := Ω) f) :
    ∃ F : ActualBoundaryC2Holder (Ω := Ω) a,F.1=f := by
  refine ⟨⟨f,fun i => ?_⟩,rfl⟩
  refine ⟨(hf i).of_le (by simp),?_⟩
  letI : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) [×2]→L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) [×2]→L[ℝ] ℝ) := inferInstance
  obtain ⟨C,M,hTop,_hCap⟩ := exists_global_holder_bound_of_smooth_compact
    (iteratedFDeriv ℝ 2 (actualBoundaryLocalizedCoordinate f i))
    ((hf i).iteratedFDeriv_right (by simp))
    ((actual_boundary_localized_coordinate_hasCompactSupport f i).iteratedFDeriv 2) a ha
  exact hTop.memHolder

end WeightedCalderon.CriticalRegularity
