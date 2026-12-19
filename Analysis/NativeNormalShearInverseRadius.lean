module
public import NativeNormalShearRadialGeometry
public import NativeEvenReflectionCalculus
import Mathlib.Tactic

/-! The ACTUAL inverse normal shear has exactly the same Euclidean operator
norm and radius factor. It is conjugate to the forward shear by the genuine
normal reflection, an isometry. Thus the common forward radius bound already
controls inverse images of physical boundary half-balls; no inverse-radius
certificate or condition-number equality is assumed.
Attribution: pinned PDEAtlas native coordinate/reflection and Mathlib operator
norms, with the credited actual normal shear. New proofs: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace SobolevSpace.Trace.HalfSpace
open scoped Sobolev
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalPointShear_neg_reflect_conjugate
    (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeNormalPointShear (-v) x =
      HalfSpace.reflect (m+1) (nativeNormalPointShear v (HalfSpace.reflect (m+1) x)) := by
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hRlast (y : EuclideanSpace ℝ (Fin (m+1))) :
      HalfSpace.reflect (m+1) y (Fin.last m) = -y (Fin.last m) := by
    simpa only [hlast] using HalfSpace.reflect_apply_last (n := m+1) y
  have hRtan (y : EuclideanSpace ℝ (Fin (m+1))) (i : Fin m) :
      HalfSpace.reflect (m+1) y i.castSucc = y i.castSucc := by
    apply HalfSpace.reflect_apply_of_ne_last (n := m+1)
    rw [hlast]
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_last] at hv
    omega
  ext i
  induction i using Fin.lastCases with
  | last =>
      simp only [nativeNormalPointShear_height,hRlast,neg_neg]
  | cast i =>
      simp only [nativeNormalPointShear_castSucc,hRtan,hRlast,PiLp.neg_apply]
      ring

theorem nativeNormalPointShear_opNorm_neg
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖(nativeNormalPointShear (-v)).toContinuousLinearMap‖ =
      ‖(nativeNormalPointShear v).toContinuousLinearMap‖ := by
  have hle (w : EuclideanSpace ℝ (Fin m)) :
      ‖(nativeNormalPointShear (-w)).toContinuousLinearMap‖ ≤
        ‖(nativeNormalPointShear w).toContinuousLinearMap‖ := by
    apply (nativeNormalPointShear (-w)).toContinuousLinearMap.opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖nativeNormalPointShear (-w) x‖ ≤
      ‖(nativeNormalPointShear w).toContinuousLinearMap‖ * ‖x‖
    rw [nativeNormalPointShear_neg_reflect_conjugate,HalfSpace.norm_reflect]
    have hb := (nativeNormalPointShear w).toContinuousLinearMap.le_opNorm
      (HalfSpace.reflect (m+1) x)
    change ‖nativeNormalPointShear w (HalfSpace.reflect (m+1) x)‖ ≤
      ‖(nativeNormalPointShear w).toContinuousLinearMap‖ *
        ‖HalfSpace.reflect (m+1) x‖ at hb
    simpa only [HalfSpace.norm_reflect] using hb
  exact le_antisymm (hle v) (by simpa only [neg_neg] using hle (-v))

theorem nativeNormalShearRadiusFactor_neg
    (v : EuclideanSpace ℝ (Fin m)) :
    nativeNormalShearRadiusFactor (-v) = nativeNormalShearRadiusFactor v := by
  simp only [nativeNormalShearRadiusFactor,nativeNormalPointShear_opNorm_neg]

end WeightedCalderon.CriticalRegularity
