module
public import OriginalHolderNonlinearModel
public import FullHolderDirectSpatialCurveReading
public import ActualWeightedPFluxDivergenceParameterDerivative
public import ActualBanachParameterLineDerivative
public import FullHolderDirichletCurveSmallness
/-! Actual parameter lines in the full zero-frontier Banach space have
the SAME original spatial p-flux reading. The local norm condition is
derived by continuity, and actual scalar/gradient germs identify every
chosen representative. No branch or PDE certificate is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

def originalHolderPartialDerivative
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    OriginalHolderZero D a →L[ℝ] OriginalHolderScalar D a :=
  actualSecondVariableDerivative
    (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1)
      (B.coefficient,0)

theorem originalHolder_normalized_curve_eventually_small
    (D : SmoothBoundedDomain (m+1)) (a : ℝ)
    (f0 : OriginalHolder2 D a) (inv0 : OriginalHolderScalar D a)
    (v : OriginalHolderZero D a) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ‖holderNormalizedSquaredLength (closure (D.carrier : Set E)) (m+1) a
        f0.val.2.1 inv0 (f0+t • v.val).val.2.1‖ < 1 := by
  exact holder_normalized_gradient_parameter_curve_eventually_small
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a
    {x | (x : E)∈frontier (D.carrier : Set E)} f0 inv0 v

theorem originalHolderMap_eventually_spatial_curve
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (v : OriginalHolderZero D a) (H : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hHRead : ∀ x : closure (D.carrier : Set E),
      H x=holderScalarValue _ v.val.val.1 x) :
    ∀ᶠ t : ℝ in 𝓝 0,∀ x∈(D.carrier : Set E),
      holderScalarValue (closure (D.carrier : Set E))
        (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1
          (B.coefficient,t • v)) (originalHolderClosureRetraction D x) =
        PDE.divergence
          (fun y => flux p (gamma y) (gradient B.psi y+t • gradient H y)) x := by
  exact holderDirichletMap_direct_actual_spatial_curve
    (D.carrier : Set E) D.carrier.isOpen (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a p
    {x | (x : E)∈frontier (D.carrier : Set E)}
    B.coefficient B.scalar B.reciprocal B.power0 B.power1
    B.positive B.reciprocal_value B.power0_value B.power1_value
    gamma B.psi (B.smooth.of_le (by simp)) B.coefficient_value B.scalar_value
    v H hH hHRead

end WeightedCalderon.HolderBanach
end
