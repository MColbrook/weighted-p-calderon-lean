module
public import TopJetHolderBanachSpaces
public import FullHolderContinuousTopJetRealization
public import Mathlib.Analysis.Normed.Operator.Banach
/-! Genuine equivalence of the full closed Holder jet models with the
conventional top-jet-only Banach norms. Lower Holder bounds are derived,
then the actual Banach open-mapping theorem gives continuous inverses.
No lower-jet norm / extension estimate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

def fullHolder1ToTop (X : Type u) [MetricSpace X]
    (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    FullHolder1 X n r U hU a →L[ℝ] TopHolder1 X n r U hU a :=
  (((holderScalarBCFCLM X a).comp (fullHolder1ValueCLM X n r U hU a)).prod
    (fullHolder1GradientCLM X n r U hU a)).codRestrict
      (topHolder1Graph X n r U hU a).toSubmodule (fun f => f.property)

def fullHolder2ToTop (X : Type u) [MetricSpace X]
    (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    FullHolder2 X n r U hU a →L[ℝ] TopHolder2 X n r U hU a := by
  let L : FullHolder2 X n r U hU a →L[ℝ] TopHolder2Ambient X n a :=
    ((holderScalarBCFCLM X a).comp (fullHolder2ValueCLM X n r U hU a)).prod
      ((ContinuousLinearMap.pi (fun i : Fin n =>
        (holderScalarBCFCLM X a).comp
          ((ContinuousLinearMap.proj i).comp (fullHolder2GradientCLM X n r U hU a)))).prod
        (fullHolder2HessianCLM X n r U hU a))
  refine L.codRestrict (topHolder2Graph X n r U hU a).toSubmodule ?_
  intro f
  constructor
  · intro x hx
    change HasFDerivAt (fun y => holderScalarValue X f.val.1 (r y))
      (boundedCoordinateDifferentialCLM X n
        (fun i => holderScalarBCFCLM X a (f.val.2.1 i)) (r x)) x
    rw [boundedCoordinateDifferentialCLM_apply]
    exact fullHolder2_hasFDerivAt X n r U hU a f hx
  · apply ClosedSubmodule.mem_iInf.mpr
    intro i x hx
    change HasFDerivAt (fun y => holderScalarValue X (f.val.2.1 i) (r y))
      (holderCoordinateDifferentialCLM X n a (f.val.2.2 i) (r x)) x
    rw [holderCoordinateDifferentialCLM_apply]
    exact fullHolder2_gradient_hasFDerivAt X n r U hU a f i hx

theorem fullHolder1ToTop_injective (X : Type u) [MetricSpace X]
    (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    Function.Injective (fullHolder1ToTop X n r U hU a) := by
  intro f g heq
  have hValue : f.val.1=g.val.1 := by
    apply holderScalar_value_injective X a
    funext x
    exact congrArg (fun F : TopHolder1 X n r U hU a => F.val.1 x) heq
  have hGrad : f.val.2=g.val.2 :=
    congrArg (fun F : TopHolder1 X n r U hU a => F.val.2) heq
  exact Subtype.ext (Prod.ext hValue hGrad)

theorem fullHolder2ToTop_injective (X : Type u) [MetricSpace X]
    (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) :
    Function.Injective (fullHolder2ToTop X n r U hU a) := by
  intro f g heq
  have hValue : f.val.1=g.val.1 := by
    apply holderScalar_value_injective X a
    funext x
    exact congrArg (fun F : TopHolder2 X n r U hU a => F.val.1 x) heq
  have hGrad : f.val.2.1=g.val.2.1 := by
    funext i
    apply holderScalar_value_injective X a
    funext x
    exact congrArg (fun F : TopHolder2 X n r U hU a => F.val.2.1 i x) heq
  have hHess : f.val.2.2=g.val.2.2 :=
    congrArg (fun F : TopHolder2 X n r U hU a => F.val.2.2) heq
  exact Subtype.ext (Prod.ext hValue (Prod.ext hGrad hHess))

theorem fullHolder1ToTop_surjective
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) :
    Function.Surjective (fullHolder1ToTop (closure U) n r U hU.isOpen a) := by
  intro f
  let fC : C(closure U,ℝ) := ⟨f.val.1,f.val.1.continuous⟩
  let gC : Fin n → C(closure U,ℝ) := fun i =>
    ⟨holderScalarValue (closure U) (f.val.2 i),(f.val.2 i).val.1.continuous⟩
  obtain ⟨F,hF,hFc,hFRead,hFDRead⟩ :=
    exists_actual_C1_extension_of_closed_coordinate_jet r hR fC gC
      (fun x hx => topHolder1_hasFDerivAt (closure U) n r U hU.isOpen a f hx)
  obtain ⟨fH,hfH⟩ := exists_holderScalar_of_compact_C1 (closure U) a ha0 ha1 F hF hFc
  have hRead (x : closure U) : holderScalarValue (closure U) fH x=f.val.1 x :=
    (hfH x).trans (hFRead x)
  let fFull : FullHolder1 (closure U) n r U hU.isOpen a :=
    fullHolder1OfReadings (closure U) n r U hU.isOpen a fH f.val.2 (by
      intro x hx
      simpa only [hRead] using
        topHolder1_hasFDerivAt (closure U) n r U hU.isOpen a f hx)
  refine ⟨fFull,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    exact hRead
  · rfl

theorem fullHolder2ToTop_surjective
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) :
    Function.Surjective (fullHolder2ToTop (closure U) n r U hU.isOpen a) := by
  intro f
  let fC : C(closure U,ℝ) := ⟨f.val.1,f.val.1.continuous⟩
  let gC : Fin n → C(closure U,ℝ) := fun i => ⟨f.val.2.1 i,(f.val.2.1 i).continuous⟩
  obtain ⟨F,hFValue,hFGrad,hFHess⟩ :=
    exists_actual_fullHolder2_of_continuous_top_jet r hR a ha0 ha1 fC gC f.val.2.2
      (fun x hx => topHolder2_hasFDerivAt (closure U) n r U hU.isOpen a f hx)
      (fun i x hx => topHolder2_gradient_hasFDerivAt
        (closure U) n r U hU.isOpen a f i hx)
  refine ⟨F,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    exact hFValue
  · apply Prod.ext
    · funext i
      apply BoundedContinuousFunction.ext
      exact hFGrad i
    · exact hFHess

def fullHolder1TopContinuousLinearEquiv
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) :
    FullHolder1 (closure U) n r U hU.isOpen a ≃L[ℝ]
      TopHolder1 (closure U) n r U hU.isOpen a :=
  by
    simpa only using! (ContinuousLinearEquiv.ofBijective
      (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ)
      (E := FullHolder1 (closure U) n r U hU.isOpen a)
      (F := TopHolder1 (closure U) n r U hU.isOpen a)
      (fullHolder1ToTop (closure U) n r U hU.isOpen a)
      (LinearMap.ker_eq_bot.mpr
        (fullHolder1ToTop_injective (closure U) n r U hU.isOpen a))
      (LinearMap.range_eq_top.mpr (fullHolder1ToTop_surjective r hR a ha0 ha1)))

def fullHolder2TopContinuousLinearEquiv
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) :
    FullHolder2 (closure U) n r U hU.isOpen a ≃L[ℝ]
      TopHolder2 (closure U) n r U hU.isOpen a :=
  by
    simpa only using! (ContinuousLinearEquiv.ofBijective
      (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ)
      (E := FullHolder2 (closure U) n r U hU.isOpen a)
      (F := TopHolder2 (closure U) n r U hU.isOpen a)
      (fullHolder2ToTop (closure U) n r U hU.isOpen a)
      (LinearMap.ker_eq_bot.mpr
        (fullHolder2ToTop_injective (closure U) n r U hU.isOpen a))
      (LinearMap.range_eq_top.mpr (fullHolder2ToTop_surjective r hR a ha0 ha1)))

end WeightedCalderon.HolderBanach
end
