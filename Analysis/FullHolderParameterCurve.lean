module
public import FullHolderDirichletCurveSmallness
/-! Actual affine full-jet curve. The small calculus context fixes the
inherited scalar actions before use in PDE modules. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

def holderFull2ParameterCurve (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (t : ℝ) :
    FullHolder2 X n r U hU a := f0+t • v.val

theorem holderFull2ParameterCurve_value
    (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (t : ℝ) (x : X) :
    holderScalarValue X (holderFull2ParameterCurve X n r U hU a B f0 v t).val.1 x=
      holderScalarValue X f0.val.1 x+t*holderScalarValue X v.val.val.1 x := rfl

theorem holderFull2ParameterCurve_eventually_small
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ‖holderNormalizedSquaredLength X n a f0.val.2.1 inv0
        (holderFull2ParameterCurve X n r U hU a B f0 v t).val.2.1‖ < 1 :=
  holder_normalized_gradient_parameter_curve_eventually_small X n r U hU a B f0 inv0 v

theorem holderNonlinearDirichletMap_apply_parameter_curve (p : ℝ)
    (f0 : FullHolder2 X n r U hU a) (inv0 pow0 pow1 : HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) (t : ℝ) :
    holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1 (coefficient,t • v)=
      holderPFluxDivergence X n a p f0.val.2.1 inv0 pow0 pow1
        ((coefficient.val.1,coefficient.val.2),
         ((holderFull2ParameterCurve X n r U hU a B f0 v t).val.2.1,
          (holderFull2ParameterCurve X n r U hU a B f0 v t).val.2.2)) := rfl

end WeightedCalderon.HolderBanach
end
