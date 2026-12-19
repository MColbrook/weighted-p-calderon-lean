module
public import NativeNormalShearCoefficients
import Mathlib.Tactic

/-! Literal matrix entries of the actual native normal shear.
These identities connect the genuine change-of-variables operator to frozen
coefficient algebra. Reuses PDEAtlas actual tangential/normal equivalence and
Mathlib Euclidean basis calculus. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalPointShear_castSucc
    (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (m+1))) (i : Fin m) :
    nativeNormalPointShear v x i.castSucc =
      x i.castSucc - x (Fin.last m) * v i := by
  change joinTangentialNormal (normalPointShear v (splitTangentialNormal x)) i.castSucc = _
  rw [joinTangentialNormal_castSucc]
  change ((splitTangentialNormal x).1 - (splitTangentialNormal x).2 • v) i = _
  simp only [PiLp.sub_apply,PiLp.smul_apply,splitTangentialNormal_fst_apply,
    splitTangentialNormal_snd,smul_eq_mul]

theorem nativeNormalShearMatrix_last_row
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin (m+1)) :
    nativeNormalShearMatrix v (Fin.last m) j = if j = Fin.last m then 1 else 0 := by
  change nativeNormalPointShear v (EuclideanSpace.single j 1) (Fin.last m) = _
  rw [nativeNormalPointShear_height]
  by_cases hj : j = Fin.last m <;> simp [hj,eq_comm]

theorem nativeNormalShearMatrix_castSucc_row
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin (m+1)) :
    nativeNormalShearMatrix v i.castSucc j =
      (if j = i.castSucc then 1 else 0) -
        (if j = Fin.last m then 1 else 0) * v i := by
  change nativeNormalPointShear v (EuclideanSpace.single j 1) i.castSucc = _
  rw [nativeNormalPointShear_castSucc]
  by_cases hj : j = i.castSucc <;> by_cases hn : j = Fin.last m <;>
    simp [hj,hn,eq_comm]

theorem nativeNormalShearMatrix_tangent_block
    (v : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    nativeNormalShearMatrix v i.castSucc j.castSucc = if j = i then 1 else 0 := by
  rw [nativeNormalShearMatrix_castSucc_row]
  simp

theorem nativeNormalShearMatrix_normal_column
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    nativeNormalShearMatrix v i.castSucc (Fin.last m) = -v i := by
  rw [nativeNormalShearMatrix_castSucc_row]
  have hne : Fin.last m ≠ i.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_castSucc] at hv
    omega
  simp [hne]

end WeightedCalderon.CriticalRegularity
