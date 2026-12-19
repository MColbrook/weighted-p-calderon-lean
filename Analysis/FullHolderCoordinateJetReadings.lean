module
public import FullHolderCoordinateJetBanachSpaces
/-! Actual jet readout, full reading constructors, bounded coordinate
projections and the closed zero-boundary subspace. New: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)

def fullHolder1ValueCLM : FullHolder1 X n r U hU a →L[ℝ] HolderScalar X a :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (fullHolder1Graph X n r U hU a).toSubmodule.subtypeL

def fullHolder1GradientCLM :
    FullHolder1 X n r U hU a →L[ℝ] (Fin n → HolderScalar X a) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (fullHolder1Graph X n r U hU a).toSubmodule.subtypeL

def fullHolder2ValueCLM : FullHolder2 X n r U hU a →L[ℝ] HolderScalar X a :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (fullHolder2Graph X n r U hU a).toSubmodule.subtypeL

def fullHolder2GradientCLM :
    FullHolder2 X n r U hU a →L[ℝ] (Fin n → HolderScalar X a) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (fullHolder2Graph X n r U hU a).toSubmodule.subtypeL

def fullHolder2HessianCLM :
    FullHolder2 X n r U hU a →L[ℝ] (Fin n → Fin n → HolderScalar X a) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (fullHolder2Graph X n r U hU a).toSubmodule.subtypeL

def fullHolder1OfReadings (f : HolderScalar X a) (g : Fin n → HolderScalar X a)
    (hfg : ∀ x∈U, HasFDerivAt (fun y => holderScalarValue X f (r y))
      (∑ i : Fin n,holderScalarValue X (g i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    FullHolder1 X n r U hU a := by
  refine ⟨(f,g),?_⟩
  change ∀ x∈U, HasFDerivAt (fun y => holderScalarValue X f (r y))
    (holderCoordinateDifferentialCLM X n a g (r x)) x
  intro x hx
  rw [holderCoordinateDifferentialCLM_apply]
  exact hfg x hx

def fullHolder2OfReadings (f : HolderScalar X a)
    (g : Fin n → HolderScalar X a) (H : Fin n → Fin n → HolderScalar X a)
    (hfg : ∀ x∈U, HasFDerivAt (fun y => holderScalarValue X f (r y))
      (∑ i : Fin n,holderScalarValue X (g i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hgH : ∀ i : Fin n,∀ x∈U, HasFDerivAt (fun y => holderScalarValue X (g i) (r y))
      (∑ j : Fin n,holderScalarValue X (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    FullHolder2 X n r U hU a := by
  refine ⟨(f,g,H),?_⟩
  constructor
  · exact (fullHolder1OfReadings X n r U hU a f g hfg).property
  · apply ClosedSubmodule.mem_iInf.mpr
    intro i
    exact (fullHolder1OfReadings X n r U hU a (g i) (H i) (hgH i)).property

theorem fullHolder2_hasFDerivAt (f : FullHolder2 X n r U hU a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => holderScalarValue X f.val.1 (r y))
      (∑ i : Fin n,holderScalarValue X (f.val.2.1 i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  let f1 : FullHolder1 X n r U hU a := ⟨(f.val.1,f.val.2.1),f.property.1⟩
  exact fullHolder1_hasFDerivAt X n r U hU a f1 hx

theorem fullHolder2_gradient_hasFDerivAt (f : FullHolder2 X n r U hU a)
    (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    HasFDerivAt (fun y => holderScalarValue X (f.val.2.1 i) (r y))
      (∑ j : Fin n,holderScalarValue X (f.val.2.2 i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have hi := ClosedSubmodule.mem_iInf.mp f.property.2 i
  let fi : FullHolder1 X n r U hU a := ⟨(f.val.2.1 i,f.val.2.2 i),hi⟩
  exact fullHolder1_hasFDerivAt X n r U hU a fi hx

def fullHolder2ZeroBoundary (B : Set X) :
    ClosedSubmodule ℝ (FullHolder2 X n r U hU a) where
  carrier := {f | ∀ x∈B, holderScalarValue X f.val.1 x=0}
  zero_mem' := by intro x hx; rfl
  add_mem' := by
    intro f g hf hg x hx
    change holderScalarValue X f.val.1 x+holderScalarValue X g.val.1 x=0
    rw [hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro t f hf x hx
    change t • holderScalarValue X f.val.1 x=0
    rw [hf x hx,smul_zero]
  isClosed' := by
    change IsClosed {f : FullHolder2 X n r U hU a |
      ∀ x∈B, holderScalarValue X f.val.1 x=0}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro hx
    apply isClosed_eq
    · exact (holderScalarEvalCLM X a x).continuous.comp
        (fullHolder2ValueCLM X n r U hU a).continuous
    · exact continuous_const

instance fullHolder2ZeroBoundaryComplete (B : Set X) :
    CompleteSpace (fullHolder2ZeroBoundary X n r U hU a B) :=
  (fullHolder2ZeroBoundary X n r U hU a B).isClosed'.isComplete.completeSpace_coe

end WeightedCalderon.HolderBanach
end
