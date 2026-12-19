module
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry
/-! Recover the TRUE local source law and value symmetry of the SAME Q
from its actually constructed residual Q-S. The native inverse S is the
exact one subtracted in matchedPhysicalSourceResidual. This is algebraic
recovery, not a replacement of the selected coupled source by S.
Codex AI; attributed native variational inverse
and actual source residual constructions plus real inner-product algebra. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped Sobolev ENNReal InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_source_local_equation_of_matched_residual
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1)))
    (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆T →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A)
          (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q F)
          (cutoffH10 D.carrier.isOpen σ v)=0)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hσ : tsupport σ.toFun⊆T)
    (v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    variableCoeffForm (multiplicationCoefficientOperator A) (Q F)
      (cutoffH10 D.carrier.isOpen σ v)=
      loadFunctional F (cutoffH10 D.carrier.isOpen σ v) := by
  have h := hR F σ hσ v
  change variableCoeffForm (multiplicationCoefficientOperator A)
    (Q F-matrixDirichletSource (Nat.succ_pos m) D.bounded A hA F)
      (cutoffH10 D.carrier.isOpen σ v)=0 at h
  rw [map_sub,ContinuousLinearMap.sub_apply,
    matrixDirichletSource_weak (Nat.succ_pos m) D.bounded A hA] at h
  exact sub_eq_zero.mp h

theorem actual_source_value_symmetry_of_matched_residual
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α) (hSym : AESymmetricCoefficient A)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (hR : ∀ F H,
      ⟪baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q F),H⟫_ℝ=
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q H)⟫_ℝ)
    (F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) :
    ⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ := by
  let S := matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
  have h := hR F H
  change ⟪baseCoordCLM (Q F-S F),H⟫_ℝ=⟪F,baseCoordCLM (Q H-S H)⟫_ℝ at h
  simp only [map_sub,inner_sub_left,inner_sub_right] at h
  have hs := matrixDirichletSource_value_symmetry (Nat.succ_pos m) D.bounded A hA hSym F H
  change ⟪baseCoordCLM (S F),H⟫_ℝ=⟪F,baseCoordCLM (S H)⟫_ℝ at hs
  linarith

end WeightedCalderon.PhysicalExterior
