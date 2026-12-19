module
public import HigherScalarCommutatorClassicalReading
public import ActualNativeClassicalReadingBelowOrder
public import FiniteFamilyDirectionalJetHolder
/-! Literal known lower data used in the finite tangential induction.
This record contains the actual native state, coefficients and load, the
genuine all-H10 weak equation, and actual lower classical readings on one
open room. It does not contain the desired next regularity conclusion.
The extra native state graph is constructed by the local principal gain;
the classical state is only of the PREVIOUS finite order. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure ActualFiniteTangentialData (n r : ℕ) [Fact (0<n)]
    (O K : Set (ℝ^n)) (a : NNReal) where
  A : Fin n→Fin n→W^{r+1,∞}(HalfSpace.upper n)
  F : Fin n→W^{r+1,2}(HalfSpace.upper n)
  f : W^{r,2}(HalfSpace.upper n)
  U : W^{r+2,2}(HalfSpace.upper n)
  trace : lowerOrderCLM (by omega : 1≤r+2) U∈
    (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule
  weak : ∀ V : H¹₀(HalfSpace.upper n),
    variableCoeffForm
      (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
      ⟨lowerOrderCLM (by omega : 1≤r+2) U,trace⟩ V=
        (∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V))+
          inner ℝ (wkpBaseCoordinateCLM f) (baseCoordCLM V)
  coeff : Fin n→Fin n→ℝ^n→ℝ
  load : Fin n→ℝ^n→ℝ
  value : ℝ^n→ℝ
  scalar : ℝ^n→ℝ
  coeff_smooth : ∀ i j,ContDiff ℝ (r+1) (coeff i j)
  load_smooth : ∀ i,ContDiff ℝ (r+1) (load i)
  value_smooth : ContDiff ℝ (r+1) value
  scalar_smooth : ContDiff ℝ r scalar
  Ca : NNReal
  Cf : NNReal
  Cu : NNReal
  Cq : NNReal
  coeff_holder : ∀ i j,HolderOnWith Ca a
    (iteratedFDeriv ℝ (r+1) (coeff i j)) K
  load_holder : ∀ i,HolderOnWith Cf a
    (iteratedFDeriv ℝ (r+1) (load i)) K
  value_holder : HolderOnWith Cu a (iteratedFDeriv ℝ (r+1) value) K
  scalar_holder : HolderOnWith Cq a (iteratedFDeriv ℝ r scalar) K
  coeff_reading : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
    =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] coeff i j
  load_reading : ∀ i,(wkpBaseCoordinateCLM (F i) : ℝ^n→ℝ)
    =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] load i
  value_reading : (wkpBaseCoordinateCLM U : ℝ^n→ℝ)
    =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] value
  scalar_reading : (wkpBaseCoordinateCLM f : ℝ^n→ℝ)
    =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] scalar

end WeightedCalderon.CriticalRegularity
