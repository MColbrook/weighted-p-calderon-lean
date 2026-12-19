module
public import ActualTransverseFourierCoordinateSplit
/-! The constructed volume-preserving coordinate split carries the literal
coordinate axes to the manuscript's b/transverse axes. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actualProductCoordinateSplit_symm_b_axis (m : ℕ) :
    (actualProductCoordinateSplit m).symm
      ((0,EuclideanSpace.basisFun (Fin 1) ℝ 0),0) =
        EuclideanSpace.basisFun (Fin (2+m)) ℝ (Fin.castAdd m (1 : Fin 2)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;>
      simp [actualProductCoordinateSplit_symm_first,actualProductCoordinateSplit_symm_second,
        EuclideanSpace.basisFun_apply]
  · simp [actualProductCoordinateSplit_symm_transverse,EuclideanSpace.basisFun_apply]
    intro h
    have hv := congrArg Fin.val h
    change 2+j.val = 1 at hv
    omega

theorem actualProductCoordinateSplit_symm_transverse_axis (m : ℕ) (j : Fin m) :
    (actualProductCoordinateSplit m).symm
      ((0,0),EuclideanSpace.basisFun (Fin m) ℝ j) =
        EuclideanSpace.basisFun (Fin (2+m)) ℝ (Fin.natAdd 2 j) := by
  ext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · fin_cases k <;>
      simp [actualProductCoordinateSplit_symm_first,actualProductCoordinateSplit_symm_second,
        EuclideanSpace.basisFun_apply]
    all_goals
      intro h
      have hv := congrArg Fin.val h
      first
      | change (0 : ℕ) = 2+j.val at hv
      | change (1 : ℕ) = 2+j.val at hv
      omega
  · simp [actualProductCoordinateSplit_symm_transverse,EuclideanSpace.basisFun_apply]

end WeightedCalderon.TransverseFourier
end
