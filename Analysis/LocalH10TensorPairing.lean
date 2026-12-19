module

public import LinearizedTestEquation

/-! A true local coefficient form identity for an actual H10 state.
Only the coefficient entries paired against the compact test support must
agree with the original DJ tensor; arbitrary coefficients outside that
support are permitted. Genuine L-infinity/L2 products and finite sums
supply integrability. This is a new generic specialization of the
previous collar form calculation, by the same AI author; pinned
PDEAtlas Apache-2.0 variational products and attributed DJ matrix algebra
are reused. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.LinearizedLocal

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace Gradient

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

theorem local_H10_form_eq_tensor_test
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (W : Set (Space (m+1)))
    (A : Fin (m+1) → Fin (m+1) →
      DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hA : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W →
        A i j x = coefficient p γ a i j x)
    (u : H¹₀((D.carrier : Set (Space (m+1)))))
    (φ : SmoothTest D.carrier)
    (hφ : tsupport (φ : Space (m+1) → ℝ) ⊆ W) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      u (testFunctionToH10 (atlasTestOfSmooth φ)) =
        ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u.val x),
          gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
  let U := u
  let t := testFunctionToH10 (atlasTestOfSmooth φ)
  have hUA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W → ∀ j : Fin (m+1),
      wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x =
        (wkpGradientCLM U.val x) j := by
    filter_upwards [wkpGradientCLM_apply_ae U.val] with x hx hxW j
    exact (hx j).symm
  have ht : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i : Fin (m+1),
      derivCoordCLM i t x = (gradient (φ : Space (m+1) → ℝ) x) i :=
    ae_all_iff.mpr fun i => (derivCoordCLM_testFunction_apply_ae i (atlasTestOfSmooth φ)).mono
      (fun x hx => hx.trans (PDE.gradient_apply_eq_partialDeriv
        (φ : Space (m+1) → ℝ) x i).symm)
  have hAA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i j : Fin (m+1), x ∈ W →
      A i j x = LinearizedLocal.coefficient p γ a i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hA i j
  have hsum : (fun x => ∑ i : Fin (m+1), ∑ j : Fin (m+1),
      A i j x * wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x *
        derivCoordCLM i t x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
          gradient (φ : Space (m+1) → ℝ) x⟫_ℝ := by
    filter_upwards [hUA,ht,hAA] with x hxU hxt hxA
    by_cases hxW : x ∈ W
    · calc
        _ = ∑ i : Fin (m+1), ∑ j : Fin (m+1),
            LinearizedLocal.coefficient p γ a i j x *
              (wkpGradientCLM U.val x) j *
                (gradient (φ : Space (m+1) → ℝ) x) i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hxA i j hxW,hxU hxW j,hxt i]
        _ = _ := LinearizedLocal.matrix_bilinear _ _ _
    · have hnot : x ∉ tsupport (φ : Space (m+1) → ℝ) := fun hs => hxW (hφ hs)
      have hz : gradient (φ : Space (m+1) → ℝ) x = 0 := by
        simp only [gradient,fderiv_of_notMem_tsupport ℝ hnot,map_zero]
      rw [hz,inner_zero_right]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have ht0 : derivCoordCLM i t x = 0 :=
        (hxt i).trans (congrArg (fun v : Space (m+1) => v i) hz)
      exact mul_eq_zero_of_right _ ht0
  have hint (i j : Fin (m+1)) :=
    (LinearizedLocal.interior_term_integral A U.val t i j).1
  have hform : interiorVariableCoeffForm (multiplicationCoefficientOperator A) U.val t =
      ∫ x, ∑ i : Fin (m+1), ∑ j : Fin (m+1),
        A i j x * wkpCoordinateCLM (singleDerivIndex (m+1) j) U.val x *
          derivCoordCLM i t x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := by
    rw [interiorVariableCoeffForm_apply,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hint i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_congr rfl fun j _ =>
      (LinearizedLocal.interior_term_integral A U.val t i j).2
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) U.val t = _
  rw [hform,integral_congr_ae hsum]
  rfl

end WeightedCalderon.LinearizedLocal
end
