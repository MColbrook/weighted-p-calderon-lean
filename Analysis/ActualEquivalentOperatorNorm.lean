module
public import Mathlib
/-! A genuine Banach carrier for a norm induced by an injective bounded
linear operator. The inverse bound proves completeness rather than
postulating it. Used for the exact finite weighted Sobolev graph norm.
Codex AI; standard Mathlib norm transport. -/
@[expose] public noncomputable section
namespace WeightedCalderon
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ActualOperatorNormModel
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (_L : X →L[ℝ] Z) : Type _ := X

instance actualOperatorNormModelAddCommGroup
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z) :
    AddCommGroup (ActualOperatorNormModel L) := inferInstanceAs (AddCommGroup X)

instance actualOperatorNormModelModule
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z) :
    Module ℝ (ActualOperatorNormModel L) := inferInstanceAs (Module ℝ X)

def actualOperatorNormModelEmbedding
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z) :
    ActualOperatorNormModel L →ₗ[ℝ] Z :=
  L.toLinearMap

instance actualOperatorNormModelNormedAddCommGroup
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    [Fact (Function.Injective L)] : NormedAddCommGroup (ActualOperatorNormModel L) :=
  NormedAddCommGroup.induced _ _ (actualOperatorNormModelEmbedding L)
    (show Function.Injective (actualOperatorNormModelEmbedding L) from
      (Fact.out : Function.Injective L))

instance actualOperatorNormModelNormedSpace
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    [Fact (Function.Injective L)] : NormedSpace ℝ (ActualOperatorNormModel L) :=
  NormedSpace.induced ℝ _ _ (actualOperatorNormModelEmbedding L)

theorem actual_operator_norm_model_norm
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    [Fact (Function.Injective L)] (x : ActualOperatorNormModel L) :
    ‖x‖=‖L x‖ := rfl

def actualOperatorNormModelEquiv
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    [Fact (Function.Injective L)] (K : ℝ) (hBound : ∀ x : X,‖x‖ ≤ K*‖L x‖) :
    X ≃L[ℝ] ActualOperatorNormModel L := by
  let e : X ≃ₗ[ℝ] ActualOperatorNormModel L := LinearEquiv.refl ℝ X
  exact e.toContinuousLinearEquivOfBounds ‖L‖ K
    (fun x => L.le_opNorm x) hBound

theorem actual_operator_norm_model_complete
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    [Fact (Function.Injective L)] (K : ℝ) (hBound : ∀ x : X,‖x‖ ≤ K*‖L x‖) :
    CompleteSpace (ActualOperatorNormModel L) :=
  let e := actualOperatorNormModelEquiv L K hBound
  let u : X ≃ᵤ ActualOperatorNormModel L :=
    { e.toEquiv with
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  u.completeSpace_iff.mp inferInstance

end WeightedCalderon
end
