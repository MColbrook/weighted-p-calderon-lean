module
public import FullHolderNonlinearDirichletMap
/-! Fixed zero-frontier jet shifts and their literal scalar/gradient/map
readings. The full Banach instances are fixed before native PDE use.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

def holderFull2Shift (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) : FullHolder2 X n r U hU a :=
  f0+v.val

theorem holderFull2Shift_value (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (x : X) :
    holderScalarValue X (holderFull2Shift X n r U hU a B f0 v).val.1 x=
      holderScalarValue X f0.val.1 x+holderScalarValue X v.val.val.1 x := rfl

theorem holderFull2Shift_gradient_value (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (i : Fin n) (x : X) :
    holderScalarValue X ((holderFull2Shift X n r U hU a B f0 v).val.2.1 i) x=
      holderScalarValue X (f0.val.2.1 i) x+holderScalarValue X (v.val.val.2.1 i) x := rfl

theorem holderNonlinearDirichletMap_apply_shift
    (p : ℝ) (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) :
    holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1 (coefficient,v)=
      holderPFluxDivergence X n a p f0.val.2.1 inv0 pow0 pow1
        ((coefficient.val.1,coefficient.val.2),
          ((holderFull2Shift X n r U hU a B f0 v).val.2.1,
           (holderFull2Shift X n r U hU a B f0 v).val.2.2)) := rfl

end WeightedCalderon.HolderBanach
end
