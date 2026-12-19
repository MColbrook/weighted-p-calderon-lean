module
public import LinearizedWeakForm
public import ExteriorCappedEnergy
public import PDE.Analysis.Calculus.Jacobian.Calculus

/-! True bounded scalar matrix form equals its actual tensor integral.
This generalizes and DIRECTLY REUSES the accepted matrix-bilinear and
integrable-coordinate proofs of Codex AI in LinearizedWeakForm.
The tensor is arbitrary with its actual AE matrix representative; capped
Frechet tensors are then identified by their proved real derivative.
No integral/form identification or integrability certificate is supplied.
Attribution: Palomar AI's earlier bridge, PDEAtlas Team Apache-2.0 actual
L-infinity/L2 multipliers and Mathlib finite Bochner integrals. New generic
assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem native_interior_form_eq_tensor {n : ℕ} {Ω : Set (Space n)}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (C : Space n → Space n →L[ℝ] Space n)
    (hA : ∀ i j,(A i j : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => C x (EuclideanSpace.single j 1) i)
    (u : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) :
    Integrable (fun x => ⟪C x (wkpGradientCLM u x),wkpGradientCLM v.val x⟫_ℝ)
      (SobolevSpace.domainMeasure n Ω) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v=
        ∫ x,⟪C x (wkpGradientCLM u x),wkpGradientCLM v.val x⟫_ℝ
          ∂SobolevSpace.domainMeasure n Ω := by
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,∀ i j,
      A i j x=C x (EuclideanSpace.single j 1) i :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (hA i))
  have heq : (fun x => ∑ i,∑ j,A i j x*wkpCoordinateCLM (singleDerivIndex n j) u x*
      derivCoordCLM i v x)=ᵐ[SobolevSpace.domainMeasure n Ω]
        fun x => ⟪C x (wkpGradientCLM u x),wkpGradientCLM v.val x⟫_ℝ := by
    filter_upwards [hrows,wkpGradientCLM_apply_ae u,wkpGradientCLM_apply_ae v.val]
      with x hx hu hv
    calc
      _ = ∑ i,∑ j,C x (EuclideanSpace.single j 1) i *
          (wkpGradientCLM u x) j*(wkpGradientCLM v.val x) i := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hx i j,hu j,hv i]
        rfl
      _ = _ := WeightedCalderon.LinearizedLocal.matrix_bilinear _ _ _
  have hint (i j : Fin n) := (WeightedCalderon.LinearizedLocal.interior_term_integral A u v i j).1
  have hs := integrable_finsetSum Finset.univ (fun i hi =>
    integrable_finsetSum Finset.univ (fun j hj => hint i j))
  refine ⟨hs.congr heq,?_⟩
  rw [interiorVariableCoeffForm_apply,← integral_congr_ae heq,
    integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hint i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj => hint i j)]
  exact Finset.sum_congr rfl (fun j hj => (WeightedCalderon.LinearizedLocal.interior_term_integral A u v i j).2)

 theorem capped_interior_form_eq_tensor {n : ℕ} {Ω : Set (Space n)}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : Space n → Space n)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hA : ∀ i j,(A i j : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => PDE.Analysis.jacobianMatrix (cappedRegularizedFlux p 1 ε L) (a x) i j)
    (u : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) :
    Integrable (fun x => ⟪cappedRegularizedTensor p 1 ε L (a x) (wkpGradientCLM u x),
      wkpGradientCLM v.val x⟫_ℝ) (SobolevSpace.domainMeasure n Ω) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v=
        ∫ x,⟪cappedRegularizedTensor p 1 ε L (a x) (wkpGradientCLM u x),
          wkpGradientCLM v.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω := by
  apply native_interior_form_eq_tensor A (fun x => cappedRegularizedTensor p 1 ε L (a x)) ?_ u v
  intro i j
  filter_upwards [hA i j] with x hx
  rw [hx,PDE.Analysis.jacobianMatrix_apply_eq_fderiv
    (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (a x)).differentiableAt,
    (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (a x)).fderiv]

end WeightedCalderon.Extension
