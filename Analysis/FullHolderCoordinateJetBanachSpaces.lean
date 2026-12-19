module
public import FullHolderScalarEvaluation
public import BoundedContinuousDerivativeGraph
/-! Full finite-dimensional C^(1,alpha) and C^(2,alpha) spaces with actual
coordinate jet graphs. Every coordinate is in the FULL big Holder carrier.
Closed graph construction preserves completeness, not a smooth completion. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]

def holderScalarBCFCLM (a : ℝ) : HolderScalar X a →L[ℝ] (X →ᵇ ℝ) :=
  ({toFun := fun f => f.val.1
    map_add' := by intro f g; rfl
    map_smul' := by intro t f; rfl} :
      HolderScalar X a →ₗ[ℝ] (X →ᵇ ℝ)).mkContinuous 1 (by
    intro f
    change ‖f.val.1‖≤1*‖f‖
    simpa only [one_mul] using! (le_max_left ‖f.val.1‖ ‖f.val.2‖))

def holderCoordinateDifferentialCLM (n : ℕ) (a : ℝ) :
    (Fin n → HolderScalar X a) →L[ℝ]
      (X →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  ∑ i : Fin n,
    (((ContinuousLinearMap.id ℝ ℝ).smulRight ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).compLeftContinuousBounded X).comp
        ((holderScalarBCFCLM X a).comp (ContinuousLinearMap.proj i))

@[simp] theorem holderCoordinateDifferentialCLM_apply (n : ℕ) (a : ℝ)
    (g : Fin n → HolderScalar X a) (x : X) :
    holderCoordinateDifferentialCLM X n a g x=
      ∑ i : Fin n,holderScalarValue X (g i) x • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  simp [holderCoordinateDifferentialCLM,holderScalarBCFCLM,
    ContinuousLinearMap.compLeftContinuousBounded_apply,
    ContinuousLinearMap.smulRight_apply,holderScalarValue]

abbrev FullHolder1Ambient (n : ℕ) (a : ℝ) :=
  (HolderScalar X a) × (Fin n → HolderScalar X a)

def fullHolder1Graph (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    ClosedSubmodule ℝ (FullHolder1Ambient X n a) :=
  (boundedDerivativeGraph X (EuclideanSpace ℝ (Fin n)) ℝ r U hU).comap
    (((holderScalarBCFCLM X a).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((holderCoordinateDifferentialCLM X n a).comp (ContinuousLinearMap.snd ℝ _ _)))

abbrev FullHolder1 (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :=
  fullHolder1Graph X n r U hU a

instance fullHolder1Complete (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    CompleteSpace (FullHolder1 X n r U hU a) :=
  (fullHolder1Graph X n r U hU a).isClosed'.isComplete.completeSpace_coe

theorem fullHolder1_hasFDerivAt (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)
    (f : FullHolder1 X n r U hU a) {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => holderScalarValue X f.val.1 (r y))
      (∑ i : Fin n,holderScalarValue X (f.val.2 i) (r x) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have h := f.property x hx
  change HasFDerivAt (fun y => holderScalarValue X f.val.1 (r y))
    (holderCoordinateDifferentialCLM X n a f.val.2 (r x)) x at h
  rw [holderCoordinateDifferentialCLM_apply] at h
  exact h

abbrev FullHolder2Ambient (n : ℕ) (a : ℝ) :=
  (HolderScalar X a) × ((Fin n → HolderScalar X a) ×
    (Fin n → Fin n → HolderScalar X a))

def fullHolder2Graph (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    ClosedSubmodule ℝ (FullHolder2Ambient X n a) :=
  ((fullHolder1Graph X n r U hU a).comap
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) ⊓
  ⨅ i : Fin n, (fullHolder1Graph X n r U hU a).comap
    ((((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.snd ℝ _ _)).prod
      (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

abbrev FullHolder2 (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :=
  fullHolder2Graph X n r U hU a

instance fullHolder2Complete (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    CompleteSpace (FullHolder2 X n r U hU a) :=
  (fullHolder2Graph X n r U hU a).isClosed'.isComplete.completeSpace_coe

end WeightedCalderon.HolderBanach
end
