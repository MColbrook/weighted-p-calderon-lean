module
public import ActualSingularExteriorSource
public import SingularCompletionRepresentation
public import SingularFormRange

/-! The EXACT intrinsic DATA singular completion has a bounded actual H01
representative for EVERY closure element, with literal weighted gradient,
critical constraint and energy. Bounds are derived from the fixed original
smooth positive weight and closure-continuous field. This normalizes the
earlier actual reconstruction to actualSingularInteriorSpace; it assumes
no reconstruction certificate and no critical-set nullity.
Codex AI. The genuine finite-energy H1 upgrade,
dense extension and closed pointwise multiplier proofs are reused from
SingularFormLift/SingularCompletionRepresentation/SingularFormRange,
authored by earlier Codex AI, with pinned Mathlib
extendOfNorm, Lp subsequences, Poincare and trace attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

def actualSingularH10Representative
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hlo : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  exact SingularSource.h10Representative D hp hp2 b.lower b.radius
    b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable hlo hbound

theorem actualSingularH10Representative_tensor
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (actualSingularH10Representative D hp hp2 γ a hγ ha z).val x))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        (z.val : Space (m+1) → Space (m+1)) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hlo : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  exact SingularSource.h10Representative_tensor D hp hp2 b.lower b.radius
    b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable hlo hbound z

theorem actualSingularH10Representative_critical
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM (actualSingularH10Representative D hp hp2 γ a hγ ha z).val x=0 := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hlo : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  exact SingularSource.h10Representative_critical D hp hp2 b.lower b.radius
    b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable hlo hbound z

theorem actualSingularH10Representative_energy
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    let H := actualSingularH10Representative D hp hp2 γ a hγ ha z
    Integrable (fun x => ⟪wkpGradientCLM H.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM H.val x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
    (∫ x,⟪wkpGradientCLM H.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM H.val x)⟫_ℝ
        ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier)=‖z‖^2 := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hlo : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  exact ⟨SingularSource.h10Representative_finite_energy D hp hp2 b.lower b.radius
      b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable hlo hbound z,
    SingularSource.h10Representative_energy D hp hp2 b.lower b.radius
      b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable hlo hbound z⟩

end WeightedCalderon.PhysicalExterior
