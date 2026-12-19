module
public import Proof.CalderonPatch.BoundaryNormalField
public import Proof.CalderonN.MetricPullback
public import Proof.CalderonN.LinearMetric
public import Proof.CalderonN.MetricPair
import Mathlib.Tactic

/-! Actual physical chart-normal velocities from the literal pullback matrix.
Bilinear covariance is proved for arbitrary vectors; the explicit positive
coordinate normal then gives physical unit length and tangential orthogonality.
A true inverse derivative gives the inward sign. No desired normal vector,
normal metric block, shared normal or chart certificate is supplied. These
local identities are the initial data for the actual shared physical geodesic
factory. New Codex AI; attributed pinned metric-pair,
positive-coordinate-normal and finite-coordinate algebra are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Matrix CalderonN CalderonPatch
open scoped ContDiff Matrix
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem metricPair_pullback_point (g : MetricField n) (F : X n → X n)
    (x v w : X n) :
    metricPair (pullbackMetric g F) x v w=
      metricPair g (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  let J := coordinateJacobian F x
  rw [metricPair_eq_dotProduct,metricPair_eq_dotProduct,
    ←coordinateMatrix_mulVec (fderiv ℝ F x) v,
    ←coordinateMatrix_mulVec (fderiv ℝ F x) w]
  change (fun i => v i) ⬝ᵥ ((Jᵀ*g (F x)*J) *ᵥ (fun i => w i))=
    (J *ᵥ (fun i => v i)) ⬝ᵥ (g (F x) *ᵥ (J *ᵥ (fun i => w i)))
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_mulVec,
    ←mulVec_transpose,Matrix.transpose_transpose]

omit [NeZero n] in
theorem physical_chart_normal_velocity_smooth
    (F : X n → X n) (hF : ContDiff ℝ ∞ F)
    (G : MetricField n) (hG : SmoothMetric univ G) (i : I n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ F x (positiveCoordinateNormal G i x)) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hN : ContDiff ℝ ∞ (positiveCoordinateNormal G i) :=
    contDiffOn_univ.mp (contDiffOn_positiveCoordinateNormal hG i)
  exact hD.clm_apply hN

theorem physical_chart_normal_velocity_unit
    (g G : MetricField n) (F : X n → X n) (x : X n) (i : I n)
    (hG : (G x).PosDef) (hMatch : G x=pullbackMetric g F x) :
    metricPair g (F x) (fderiv ℝ F x (positiveCoordinateNormal G i x))
      (fderiv ℝ F x (positiveCoordinateNormal G i x))=1 := by
  calc
    _ = metricPair (pullbackMetric g F) x (positiveCoordinateNormal G i x)
        (positiveCoordinateNormal G i x) := (metricPair_pullback_point g F x _ _).symm
    _ = metricPair G x (positiveCoordinateNormal G i x) (positiveCoordinateNormal G i x) := by
      unfold metricPair
      rw [←hMatch]
    _ = 1 := positiveCoordinateNormal_unit G hG i

theorem physical_chart_normal_velocity_orthogonal
    (g G : MetricField n) (F : X n → X n) (x : X n) (i : I n)
    (hG : (G x).PosDef) (hMatch : G x=pullbackMetric g F x)
    (v : X n) (hv : v i=0) :
    metricPair g (F x) (fderiv ℝ F x (positiveCoordinateNormal G i x)) (fderiv ℝ F x v)=0 := by
  calc
    _ = metricPair (pullbackMetric g F) x (positiveCoordinateNormal G i x) v :=
      (metricPair_pullback_point g F x _ _).symm
    _ = metricPair G x (positiveCoordinateNormal G i x) v := by
      unfold metricPair
      rw [←hMatch]
    _ = 0 := by rw [metricPair_positiveCoordinateNormal G hG,hv,mul_zero]

omit [NeZero n] in
theorem physical_chart_normal_velocity_positive
    (G : MetricField n) (F : X n → X n) (x : X n) (i : I n)
    (hG : (G x).PosDef) (A : X n →L[ℝ] X n)
    (hLeft : A.comp (fderiv ℝ F x)=ContinuousLinearMap.id ℝ (X n)) :
    0<(A (fderiv ℝ F x (positiveCoordinateNormal G i x))) i := by
  have he := DFunLike.congr_fun hLeft (positiveCoordinateNormal G i x)
  change A (fderiv ℝ F x (positiveCoordinateNormal G i x))=positiveCoordinateNormal G i x at he
  rw [he]
  exact positiveCoordinateNormal_transverse G hG i

end WeightedCalderon.GreenSource
