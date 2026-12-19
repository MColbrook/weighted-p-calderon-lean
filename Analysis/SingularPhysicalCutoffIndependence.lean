module
public import SingularPhysicalConormalExtension
public import BoundaryCollarCutoff

/-! Genuine singular physical form independence of the wider regular
cutoff and its positive numerical band. Canonical H1 lifts of the
second cutoff are actual admissible extensions for both forms whenever
the ACTUAL physical cutoff operators agree. Existing proved trace and
finite-energy independence give the SAME residual-field expression.
Only AE interior regular bands are required; no global singular tensor
bound, arbitrary H10 admissibility or critical-set nullity is assumed.
New Codex AI assembly of the attributed physical
trace, AE regular lift and singular Hilbert projection constructions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem regularPhysicalBoundaryForm_eq_of_physical_cutoff_eq_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (C δ₁ δ₂ : ℝ) (hC : 0≤C) (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0≤γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C)
    (χ₁ χ₂ : Space (m+1) → ℝ)
    (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₁c : HasCompactSupport χ₁) (hχ₂c : HasCompactSupport χ₂)
    (hwindow₁ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₁ → δ₁≤‖a x‖)
    (hwindow₂ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₂ → δ₂≤‖a x‖)
    (hCut : physicalBoundaryCutoff D χ₁ hχ₁ hχ₁c=physicalBoundaryCutoff D χ₂ hχ₂ hχ₂c) :
    regularPhysicalBoundaryForm D hp hp2 C δ₁ hC hδ₁ γ a hγm ham hγnonneg hγhi χ₁ hχ₁ hχ₁c=
      regularPhysicalBoundaryForm D hp hp2 C δ₂ hC hδ₂ γ a hγm ham hγnonneg hγhi χ₂ hχ₂ hχ₂c := by
  ext F H
  let U := physicalCutoffHilbertLifting D χ₂ hχ₂ hχ₂c F
  let V := physicalCutoffHilbertLifting D χ₂ hχ₂ hχ₂c H
  have hU : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) :=
    zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ₂ hC hδ₂ γ a hγm ham hγnonneg hγhi
      χ₂ hχ₂ hχ₂c hwindow₂ F
  have hV : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM V))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) :=
    zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ₂ hC hδ₂ γ a hγm ham hγnonneg hγhi
      χ₂ hχ₂ hχ₂c hwindow₂ H
  have hUT : physicalTraceTwo D U=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ₂ hχ₂ hχ₂c F) :=
    (physicalBoundaryValueTwo_fractionalTraceTwo D U).symm
  have hVT : physicalTraceTwo D V=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ₂ hχ₂ hχ₂c H) :=
    (physicalBoundaryValueTwo_fractionalTraceTwo D V).symm
  have hUT₁ : physicalTraceTwo D U=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ₁ hχ₁ hχ₁c F) := by
    rw [hCut]
    exact hUT
  have hVT₁ : physicalTraceTwo D V=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ₁ hχ₁ hχ₁c H) := by
    rw [hCut]
    exact hVT
  have h₁ := regularPhysicalBoundaryForm_extension_ae D hp hp2 C δ₁ hC hδ₁ γ a
    hγm ham hγnonneg hγhi χ₁ hχ₁ hχ₁c hwindow₁ F H U V hUT₁ hVT₁ hU hV
  have h₂ := regularPhysicalBoundaryForm_extension_ae D hp hp2 C δ₂ hC hδ₂ γ a
    hγm ham hγnonneg hγhi χ₂ hχ₂ hχ₂c hwindow₂ F H U V hUT hVT hU hV
  exact h₁.trans h₂.symm

end WeightedCalderon.WeakProblem
