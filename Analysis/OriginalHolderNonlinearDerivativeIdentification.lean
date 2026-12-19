module
public import OriginalHolderDirichletCurveSpatialReading
public import OriginalHolderPointwiseSpatialCurve
public import OriginalHolderZeroBoundaryCanonicalReading
public import FullHolderNonlinearParameterLineReading
public import ActualSmoothPositiveWeightReadings
/-! The ACTUAL second-variable Frechet derivative of the full Holder
nonlinear map has the literal original divergence-form reading. Every
zero-frontier input constructs one genuine compact ambient C2 scalar.
Parameter derivative uniqueness identifies the Banach and spatial
operators; no third derivative, linearized-PDE or operator certificate.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_original_holder_partial_derivative_spatial_reading
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (v : OriginalHolderZero D a) (H : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hRead : ∀ x : closure (D.carrier : Set E),
      H x=holderScalarValue _ v.val.val.1 x) :

    ∀ x∈(D.carrier : Set E),
        holderScalarValue (closure (D.carrier : Set E))
          (originalHolderPartialDerivative D a p gamma fBoundary u g B v)
          (originalHolderClosureRetraction D x) =
        PDE.divergence (fun y =>
          fluxDerivative p (gamma y) (gradient B.psi y) (gradient H y)) x := by
  have hPsiGradient : ContDiff ℝ 1 (gradient B.psi) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (B.smooth.fderiv_right (m := 1) (by simp))
  have hHGradient : ContDiff ℝ 1 (gradient H) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hH.fderiv_right (m := 1) (by norm_num))
  intro x hx
  have hgammaDiff : DifferentiableAt ℝ gamma x :=
    actual_smooth_positive_weight_differentiableAt_closure
      D.carrier gamma hgamma (subset_closure hx)
  have hNonzero : gradient B.psi x≠0 := by
    intro hzero
    have hPositive : 0<∑ i : Fin (m+1),(gradient B.psi x i)^2 := by
      simpa only [B.scalar_gradient] using B.positive ⟨x,subset_closure hx⟩
    simpa [hzero] using hPositive
  have hLine := holderDirichletMap_parameter_line_reading
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a
    {y | (y : E)∈frontier (D.carrier : Set E)}
    p B.scalar B.reciprocal B.power0 B.power1 B.coefficient v
    (originalHolderClosureRetraction D x)
  have hLineRead : HasDerivAt
      (fun t : ℝ => holderScalarValue (closure (D.carrier : Set E))
        (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1
          (B.coefficient,t • v)) (originalHolderClosureRetraction D x))
      (holderScalarValue (closure (D.carrier : Set E))
        (originalHolderPartialDerivative D a p gamma fBoundary u g B v)
        (originalHolderClosureRetraction D x)) 0 := by
    simpa only [originalHolderPartialDerivative,originalHolderNonlinearMap] using! hLine
  have hSpatial := actual_parameter_derivative_of_weighted_pflux_divergence
    p gamma (gradient B.psi) (gradient H) x hgammaDiff
      (hPsiGradient.differentiable (by norm_num) x)
      (hHGradient.differentiable (by norm_num) x) hNonzero
  have hCurves := originalHolderMap_eventually_spatial_curve_at
    D a p gamma fBoundary u g B v H hH hRead x hx
  exact hLineRead.unique (hSpatial.congr_of_eventuallyEq hCurves)


theorem exists_original_holder_partial_derivative_spatial_reading
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (v : OriginalHolderZero D a) :
    ∃ H : E → ℝ,
      ContDiff ℝ 2 H ∧ HasCompactSupport H ∧
      EqOn H (fun _ => 0) (frontier (D.carrier : Set E)) ∧
      (∀ x : closure (D.carrier : Set E),
        H x=holderScalarValue _ v.val.val.1 x) ∧
      ∀ x∈(D.carrier : Set E),
        holderScalarValue (closure (D.carrier : Set E))
          (originalHolderPartialDerivative D a p gamma fBoundary u g B v)
          (originalHolderClosureRetraction D x) =
        PDE.divergence (fun y =>
          fluxDerivative p (gamma y) (gradient B.psi y) (gradient H y)) x := by
  let H := Classical.choose (originalHolderZero_actual_compact_C2_reading D a v)
  have hData := Classical.choose_spec (originalHolderZero_actual_compact_C2_reading D a v)
  refine ⟨H,hData.1,hData.2.1,hData.2.2.2.2,hData.2.2.1,?_⟩
  exact actual_original_holder_partial_derivative_spatial_reading
    D a p gamma fBoundary u g hgamma B v H hData.1 hData.2.2.1

end WeightedCalderon.HolderBanach
end
