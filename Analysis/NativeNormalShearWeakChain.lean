module
public import NativeNormalShearLp
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.LocalizedPullback
import Mathlib.Tactic

/-! The actual halfspace chart of the normal shear and its genuine weak H1
chain rule. The finite-exponent pinned PDEAtlas weak chain rule is used on
the full infinite-volume halfspace; no false finite-volume premise or
classical differentiability of the weak state is used.
PDEAtlas Team Apache-2.0 weak pullback proof reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearHalfspaceChart (v : EuclideanSpace ℝ (Fin m)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))) where
  toFun := nativeNormalPointShear v
  invFun := (nativeNormalPointShear v).symm
  source := HalfSpace.upper (m+1)
  target := HalfSpace.upper (m+1)
  map_source' := by
    intro x hx
    change x ∈ nativeNormalPointShear v ⁻¹' HalfSpace.upper (m+1)
    rwa [nativeNormalPointShear_preimage_upper]
  map_target' := by
    intro y hy
    rw [← nativeNormalPointShear_preimage_upper v]
    change nativeNormalPointShear v ((nativeNormalPointShear v).symm y) ∈
      HalfSpace.upper (m+1)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
  left_inv' := fun x _ => (nativeNormalPointShear v).symm_apply_apply x
  right_inv' := fun y _ => (nativeNormalPointShear v).apply_symm_apply y
  continuousOn_toFun := (nativeNormalPointShear v).continuous.continuousOn
  continuousOn_invFun := (nativeNormalPointShear v).symm.continuous.continuousOn
  open_source := HalfSpace.isOpen_upper (m+1)
  open_target := HalfSpace.isOpen_upper (m+1)

theorem native_normal_shear_actual_weak_chain
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    HasWeakDerivativeOn (HalfSpace.upper (m+1)) [i]
      (fun x => wkpBaseCoordinateCLM U (nativeNormalPointShear v x))
      (fun x => ∑ j : Fin (m+1),
        wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x) *
          (nativeNormalPointShear v (EuclideanSpace.single i 1)) j) := by
  let E := nativeNormalShearHalfspaceChart v
  have hE : ContDiff ℝ 1 (fun x => E x) := (nativeNormalPointShear v).contDiff
  have hEi : ContDiff ℝ 1 (fun y => E.symm y) :=
    (nativeNormalPointShear v).symm.contDiff
  have hw (j : Fin (m+1)) : HasWeakDerivativeOn E.target [j]
      (wkpBaseCoordinateCLM U) (wkpCoordinateCLM (singleDerivIndex (m+1) j) U) := by
    change HasWeakDerivativeOn (HalfSpace.upper (m+1)) [j]
      (U.val (baseIndex (m+1) 1)) (U.val (singleDerivIndex (m+1) j))
    simpa only [singleDerivIndex_toList] using U.property (singleDerivIndex (m+1) j)
  have h := hasWeakDerivativeOn_comp_partialHomeomorph_W1p_of_memLp
    (Approximation.standardMollifier (m+1)) (by norm_num : (2 : ENNReal) ≠ ∞)
    hE hEi (Lp.memLp (wkpBaseCoordinateCLM U))
    (fun j => Lp.memLp (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)) hw i
  have hD (x : EuclideanSpace ℝ (Fin (m+1))) :
      fderiv ℝ (fun x => E x) x = (nativeNormalPointShear v).toContinuousLinearMap :=
    (nativeNormalPointShear v).hasFDerivAt.fderiv
  simp only [hD] at h
  change HasWeakDerivativeOn (HalfSpace.upper (m+1)) [i]
    (fun x => wkpBaseCoordinateCLM U (nativeNormalPointShear v x))
    (fun x => ∑ j : Fin (m+1),
      wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x) *
        (nativeNormalPointShear v (EuclideanSpace.single i 1)) j) at h
  exact h

end WeightedCalderon.CriticalRegularity
