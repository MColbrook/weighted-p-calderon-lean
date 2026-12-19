module
public import ActualBoundaryLocalizedCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic
/-! An ACTUAL linear ambient lift of every boundary function whose genuine
partitioned chart coordinates are Ck. It uses the fixed trace atlas cutoffs
and exact reconstruction with ONE partition factor. Smooth coordinates give
a genuinely smooth compact ambient scalar, so no caller ambient-lift hypothesis
or smooth-only replacement of the full C2,alpha data space is introduced.
Codex AI; PDEAtlas derived cutoff proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem actual_pullback_cutoff_eq_one_on_boundary_support
    (i : Fin A.N) (P : EuclideanSpace ℝ (Fin (m+1)))
    (hβ : (A.boundaryCutoff i).toFun P ≠ 0) :
    (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun P=1 := by
  have hSource := A.boundaryCutoff_support i (subset_tsupport _ hβ)
  have hImage : A.chart i P ∈ boundarySupportInTarget (n := m+1) (Ω := Ω) i :=
    ⟨P,subset_tsupport _ hβ,rfl⟩
  have hη := targetSupportCutoff_eq_one_on_boundarySupportInTarget
    (n := m+1) (Ω := Ω) i (A.chart i P) hImage
  have hTargetSupport : A.chart i P ∈ targetCutoffSupport (n := m+1) (Ω := Ω) i :=
    subset_tsupport _ (by
      change (targetSupportCutoff (n := m+1) (Ω := Ω) i).toFun (A.chart i P)≠0
      rw [hη];norm_num)
  exact pullbackSupportCutoff_eq_one_on_pullbackSupport
    (n := m+1) (Ω := Ω) i P ⟨A.chart i P,hTargetSupport,(A.chart i).left_inv hSource⟩

def actualBoundaryCoordinateLift (f : frontier Ω → ℝ) :
    EuclideanSpace ℝ (Fin (m+1)) → ℝ :=
  fun x => ∑ i : Fin A.N,(pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun x *
    actualBoundaryLocalizedCoordinate f i (flatProjection (A.chart i x))

theorem actual_boundary_coordinate_lift_affine
    (f h : frontier Ω → ℝ) (t : ℝ) :
    actualBoundaryCoordinateLift (f+t • h)=
      actualBoundaryCoordinateLift f+t • actualBoundaryCoordinateLift h := by
  funext x
  simp only [actualBoundaryCoordinateLift,actual_boundary_localized_coordinate_affine,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_boundary_coordinate_lift_hasCompactSupport
    (f : frontier Ω → ℝ) :
    HasCompactSupport (actualBoundaryCoordinateLift f) := by
  have hFun : (∑ i : Fin A.N,(fun x =>
      (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun x *
      actualBoundaryLocalizedCoordinate f i (flatProjection (A.chart i x))))=
        actualBoundaryCoordinateLift f := by
    funext x
    simp only [Finset.sum_apply,actualBoundaryCoordinateLift]
  rw [←hFun]
  exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ =>
    (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).hasCompactSupport.mul_right)

theorem actual_boundary_coordinate_lift_restrict
    (f : frontier Ω → ℝ) :
    ∀ P : frontier Ω,actualBoundaryCoordinateLift f P=f P := by
  intro P
  have hEach (i : Fin A.N) :
      (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun P *
        actualBoundaryLocalizedCoordinate f i (flatProjection (A.chart i P))=
          (A.boundaryCutoff i).toFun P*f P := by
    by_cases hSource : (P : EuclideanSpace ℝ (Fin (m+1))) ∈ (A.chart i).source
    · rw [actual_boundary_localized_coordinate_on_source f i P hSource]
      by_cases hβ : (A.boundaryCutoff i).toFun P=0
      · rw [hβ,zero_mul,mul_zero]
      · rw [actual_pullback_cutoff_eq_one_on_boundary_support i P hβ,one_mul]
    · have hCut : (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun P=0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hSource
          (tsupport_pullbackSupportCutoff_subset_source (n := m+1) (Ω := Ω) i hx))
      have hβ : (A.boundaryCutoff i).toFun P=0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hSource (A.boundaryCutoff_support i hx))
      rw [hCut,hβ,zero_mul,zero_mul]
  change (∑ i : Fin A.N,_)=_
  simp_rw [hEach]
  rw [←Finset.sum_mul,sum_boundary_partition_eq_one P.2,one_mul]

theorem actual_boundary_coordinate_lift_contDiff
    (k : ℕ∞ω) (hk : k ≤ ∞)
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (f : frontier Ω → ℝ)
    (hf : ∀ i : Fin A.N,ContDiff ℝ k (actualBoundaryLocalizedCoordinate f i)) :
    ContDiff ℝ k (actualBoundaryCoordinateLift f) := by
  apply ContDiff.sum
  intro i _
  exact ((pullbackSupportCutoff (n := m+1) (Ω := Ω) i).contDiff.of_le hk).mul
    ((hf i).comp ((flatProjectionContinuousLinearMap (n := m)).contDiff.comp
      ((he i).of_le hk)))

end WeightedCalderon.CriticalRegularity
