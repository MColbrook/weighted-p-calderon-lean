module
public import ActualNativeLinearizedForcingValues
public import ActualProductLinearDerivativeCoordinate
public import ActualLocalH1FluxScalarSource
/-! True differentiated linear equation on a local room, with the original
scalar source and exact cancellation of all Hessian terms in the load.
The global scalar source is constructed from genuine H1 flux rows and is
identified with the original local forcing by compact tests. The native
tangential derivative is the actual partial derivative of the H2 state.
No differentiated PDE or divergence-load identity is supplied.
This algebraic assembly uses the attributed genuine weak chain rule and
native weak differentiation; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem exists_actual_local_native_position_dependent_linearized_equation {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (B : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n))
    (W : WkpSpaceOn n 2 2 Ω) (k : Fin n) (T : Wkp0SpaceOn n 1 2 Ω)
    (hT : (T : WkpSpaceOn n 1 2 Ω)=partialDerivCLM k W)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hAgree : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      wkpBaseCoordinateCLM (Q i) x=q i x)
    (hLocal : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x=0) →
      (∑ i,⟪q i,derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (hChain : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S → ∀ i,
      wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
        fderiv ℝ B (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (EuclideanSpace.single k 1,wkpGradientCLM (partialDerivCLM k W) x) i)
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hA : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      a i j x=fderiv ℝ B (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (0,EuclideanSpace.single j 1) i) :
    ∃ F : Fin n → DerivLp n 2 Ω,
      (∀ V : Wkp0SpaceOn n 1 2 Ω,
        variableCoeffForm (multiplicationCoefficientOperator a) T V =
          ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) ∧
      ∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (Ω ∩ S)]
        fun x => -fderiv ℝ B (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (EuclideanSpace.single k 1,0) i-(if i=k then f x else 0) := by
  classical
  obtain ⟨fQ,_,hSource,hQ⟩ := exists_actual_local_native_H1_flux_scalar_source
    hΩ hS Q q f hAgree hLocal
  obtain ⟨F,hF,hEquation⟩ := exists_actual_native_linearized_H10_equation_from_H1_flux
    Q fQ hQ k T a
  refine ⟨F,hEquation,?_⟩
  intro i
  have hVal : (F i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => (∑ j,a i j x*derivCoordCLM j T x) -
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x -
          (if i=k then fQ x else 0) := by
    rw [hF i]
    exact actual_native_linearized_forcing_value_ae Q fQ k i T a
  have hSub : domainMeasure n (Ω ∩ S) ≤ domainMeasure n Ω :=
    domainMeasure_le inter_subset_left
  have hAm := ae_all_iff.mpr fun j => hA i j
  filter_upwards [hVal.filter_mono (ae_mono hSub),
    hChain.filter_mono (ae_mono hSub),hAm.filter_mono (ae_mono hSub),
    (wkpGradientCLM_apply_ae (partialDerivCLM k W)).filter_mono (ae_mono hSub),
    hSource,ae_restrict_mem (hΩ.inter hS).measurableSet]
    with x hFx hDx hAx hGx hfx hx
  let L := fderiv ℝ B (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hTrow (j : Fin n) :
      wkpGradientCLM (partialDerivCLM k W) x j=derivCoordCLM j T x := by
    change _=wkpCoordinateCLM (singleDerivIndex n j) (T : WkpSpaceOn n 1 2 Ω) x
    rw [hT]
    exact hGx j
  have hSum :
      (∑ j,L (0,EuclideanSpace.single j 1) i*
        wkpGradientCLM (partialDerivCLM k W) x j) =
      ∑ j,a i j x*derivCoordCLM j T x :=
    Finset.sum_congr rfl fun j _ => by rw [← hAx j hx.2,hTrow j]
  have hDqi : wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
      L (EuclideanSpace.single k 1,0) i + ∑ j,a i j x*derivCoordCLM j T x := by
    rw [hDx hx.2 i]
    exact (actual_product_linear_derivative_coordinate_expansion L
      (EuclideanSpace.single k 1) (wkpGradientCLM (partialDerivCLM k W) x) i).trans
      (congrArg (fun z : ℝ => L (EuclideanSpace.single k 1,0) i+z) hSum)
  rw [hFx,hfx,hDqi]
  change _ = -L (EuclideanSpace.single k 1,0) i-(if i=k then f x else 0)
  ring

end WeightedCalderon.CriticalRegularity
