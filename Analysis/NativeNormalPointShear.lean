module
public import NormalPointShearMeasure
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialNormal
import Mathlib.Tactic

/-! Actual Euclidean normal point shear, with fixed face, preserved height
and true Euclidean volume. The native coordinate split's pinned measure proof
and Mathlib's skew-product theorem are reused with attribution (Apache-2.0).
No determinant or pullback-PDE premise occurs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory SobolevSpace SobolevSpace.Trace.HalfSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeNormalPointShear {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m+1)) :=
  ((tangentialNormalContinuousLinearEquiv (n := m)).trans
    (normalPointShear v)).trans (tangentialNormalContinuousLinearEquiv (n := m)).symm

theorem nativeNormalPointShear_height {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeNormalPointShear v x (Fin.last m) = x (Fin.last m) := by
  simp [nativeNormalPointShear,normalPointShear]

theorem nativeNormalPointShear_fixes_face {m : ℕ}
    (v x : EuclideanSpace ℝ (Fin m)) :
    nativeNormalPointShear v (joinTangentialNormal (x,0)) =
      joinTangentialNormal (x,0) := by
  simp [nativeNormalPointShear,normalPointShear]

theorem nativeNormalPointShear_measurePreserving {m : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) :
    MeasurePreserving (nativeNormalPointShear v) := by
  let T := tangentialNormalContinuousLinearEquiv (n := m)
  let M := tangentialNormalMeasurableEquiv (n := m)
  have hT : MeasurePreserving (T : EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin m) × ℝ) volume (volume.prod volume) := by
    have he : (T : EuclideanSpace ℝ (Fin (m+1)) →
        EuclideanSpace ℝ (Fin m) × ℝ) = M := by
      funext x
      simp [T,M]
    rw [he]
    exact measurePreserving_tangentialNormalMeasurableEquiv
  have hTi : MeasurePreserving (T.symm : EuclideanSpace ℝ (Fin m) × ℝ →
      EuclideanSpace ℝ (Fin (m+1))) (volume.prod volume) volume := by
    have he : (T.symm : EuclideanSpace ℝ (Fin m) × ℝ →
        EuclideanSpace ℝ (Fin (m+1))) = M.symm := by
      funext x
      simp [T,M]
    rw [he]
    exact MeasurePreserving.symm M measurePreserving_tangentialNormalMeasurableEquiv
  exact hTi.comp ((normalPointShear_measurePreserving_product volume v).comp hT)

end WeightedCalderon.CriticalRegularity
