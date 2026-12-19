module
public import FullHolderNonlinearDirichletMap
/-! Explicit pair readings of the nonlinear jet map. These small opaque
identities avoid re-normalizing closed-submodule structures in spatial proofs.
All input and output fields are the original actual Banach jets. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

theorem holderNonlinearDirichletMap_apply_pair (p : ℝ)
    (f0 : FullHolder2 X n r U hU a) (inv0 pow0 pow1 : HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) :
    holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1 (coefficient,v)=
      holderPFluxDivergence X n a p f0.val.2.1 inv0 pow0 pow1
        ((coefficient.val.1,coefficient.val.2),
         ((f0+v.val).val.2.1,(f0+v.val).val.2.2)) := rfl

theorem holderNonlinearDirichletMap_apply_background (p : ℝ)
    (f0 : FullHolder2 X n r U hU a) (inv0 pow0 pow1 : HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a) :
    holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1 (coefficient,0)=
      holderPFluxDivergence X n a p f0.val.2.1 inv0 pow0 pow1
        ((coefficient.val.1,coefficient.val.2),(f0.val.2.1,f0.val.2.2)) := by
  have h := holderNonlinearDirichletMap_apply_pair X n r U hU a B p
    f0 inv0 pow0 pow1 coefficient 0
  simpa only [ZeroMemClass.coe_zero,add_zero] using h

end WeightedCalderon.HolderBanach
end
