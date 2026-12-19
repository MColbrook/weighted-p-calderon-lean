module
public import FullHolderCoordinateJetReadings
/-! Conventional top-jet-only full Holder Banach models: continuous
bounded value / lower jets, Holder top jet, and actual derivative identities.
The models are closed graphs, not smooth-function completions. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]

def boundedCoordinateDifferentialCLM (n : ℕ) :
    (Fin n → (X →ᵇ ℝ)) →L[ℝ]
      (X →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  ∑ i : Fin n,
    (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compLeftContinuousBounded X).comp (ContinuousLinearMap.proj i)

@[simp] theorem boundedCoordinateDifferentialCLM_apply (n : ℕ)
    (g : Fin n → (X →ᵇ ℝ)) (x : X) :
    boundedCoordinateDifferentialCLM X n g x=
      ∑ i : Fin n,g i x •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  simp [boundedCoordinateDifferentialCLM,
    ContinuousLinearMap.compLeftContinuousBounded_apply,
    ContinuousLinearMap.smulRight_apply]

def topHolder1Graph (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    ClosedSubmodule ℝ ((X →ᵇ ℝ) × (Fin n → HolderScalar X a)) :=
  (boundedDerivativeGraph X (EuclideanSpace ℝ (Fin n)) ℝ r U hU).comap
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((holderCoordinateDifferentialCLM X n a).comp
        (ContinuousLinearMap.snd ℝ _ _)))

abbrev TopHolder1 (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :=
  topHolder1Graph X n r U hU a

instance topHolder1Complete (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    CompleteSpace (TopHolder1 X n r U hU a) :=
  (topHolder1Graph X n r U hU a).isClosed'.isComplete.completeSpace_coe

abbrev TopHolder2Ambient (n : ℕ) (a : ℝ) :=
  (X →ᵇ ℝ) × ((Fin n → (X →ᵇ ℝ)) × (Fin n → Fin n → HolderScalar X a))

def topHolder2Graph (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    ClosedSubmodule ℝ (TopHolder2Ambient X n a) :=
  ((boundedDerivativeGraph X (EuclideanSpace ℝ (Fin n)) ℝ r U hU).comap
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((boundedCoordinateDifferentialCLM X n).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))) ⊓
  ⨅ i : Fin n,
    (boundedDerivativeGraph X (EuclideanSpace ℝ (Fin n)) ℝ r U hU).comap
      ((((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.snd ℝ _ _)).prod
       ((holderCoordinateDifferentialCLM X n a).comp
        (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
          (ContinuousLinearMap.snd ℝ _ _))))

abbrev TopHolder2 (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :=
  topHolder2Graph X n r U hU a

instance topHolder2Complete (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    CompleteSpace (TopHolder2 X n r U hU a) :=
  (topHolder2Graph X n r U hU a).isClosed'.isComplete.completeSpace_coe

theorem topHolder1_hasFDerivAt (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)
    (f : TopHolder1 X n r U hU a) {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => f.val.1 (r y))
      (∑ i : Fin n,holderScalarValue X (f.val.2 i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have h := f.property x hx
  change HasFDerivAt (fun y => f.val.1 (r y))
    (holderCoordinateDifferentialCLM X n a f.val.2 (r x)) x at h
  rw [holderCoordinateDifferentialCLM_apply] at h
  exact h

theorem topHolder2_hasFDerivAt (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)
    (f : TopHolder2 X n r U hU a) {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => f.val.1 (r y))
      (∑ i : Fin n,f.val.2.1 i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have h := f.property.1 x hx
  change HasFDerivAt (fun y => f.val.1 (r y))
    (boundedCoordinateDifferentialCLM X n f.val.2.1 (r x)) x at h
  rw [boundedCoordinateDifferentialCLM_apply] at h
  exact h

theorem topHolder2_gradient_hasFDerivAt (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)
    (f : TopHolder2 X n r U hU a) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => f.val.2.1 i (r y))
      (∑ j : Fin n,holderScalarValue X (f.val.2.2 i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have hi := ClosedSubmodule.mem_iInf.mp f.property.2 i
  have h := hi x hx
  change HasFDerivAt (fun y => f.val.2.1 i (r y))
    (holderCoordinateDifferentialCLM X n a (f.val.2.2 i) (r x)) x at h
  rw [holderCoordinateDifferentialCLM_apply] at h
  exact h

end WeightedCalderon.HolderBanach
end
