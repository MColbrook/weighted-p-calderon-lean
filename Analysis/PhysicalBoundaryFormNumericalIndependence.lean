module
public import SuperquadraticPhysicalBoundary
public import RegularBoundaryConormal
/-! Numerical witnesses do not change the actual physical boundary forms.
The numerical upper bounds occur only in proved integrability/continuity
witnesses for the SAME pointwise tensor and SAME Lp fields. Kernel
definitional equality (proof irrelevance) proves both identities.
Codex AI; actual imported square-root tensor and Hilbert form definitions
are reused, without introducing a new analytic assumption. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open MeasureTheory
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem superquadraticPhysicalBoundaryForm_numerical_witness_independent
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,0≤γ x)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (C1 N1 C2 N2 : ℝ) (hC1 : 0≤C1) (hN1 : 0≤N1)
    (hC2 : 0≤C2) (hN2 : 0≤N2)
    (hγ1 : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C1)
    (ha1 : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N1)
    (hγ2 : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C2)
    (ha2 : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N2) :
    superquadraticPhysicalBoundaryForm D hp C1 N1 hC1 hN1 γ a hγm hγlo hγ1 ha ha1=
      superquadraticPhysicalBoundaryForm D hp C2 N2 hC2 hN2 γ a hγm hγlo hγ2 ha ha2 := by
  rfl

theorem regularPhysicalBoundaryForm_upper_witness_independent
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,0≤γ x)
    (C1 C2 δ : ℝ) (hC1 : 0≤C1) (hC2 : 0≤C2) (hδ : 0<δ)
    (hγ1 : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C1)
    (hγ2 : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C2)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    regularPhysicalBoundaryForm D hp hp2 C1 δ hC1 hδ γ a hγm ham hγlo hγ1 χ hχ hχc=
      regularPhysicalBoundaryForm D hp hp2 C2 δ hC2 hδ γ a hγm ham hγlo hγ2 χ hχ hχc := by
  rfl

end WeightedCalderon.WeakProblem
