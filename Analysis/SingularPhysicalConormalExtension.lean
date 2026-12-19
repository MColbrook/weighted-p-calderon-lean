module

public import SingularPhysicalExtension
public import AERegularBoundary
public import FractionalTraceOperator

/-!
# Physical extension independence of the singular conormal form

Every alternate extension is an actual H1 field with the same literal
localized physical boundary trace and the actual finite-energy critical-set
constraint. The weighted-gradient membership needed for independence is
proved from physical trace equality in SingularPhysicalExtension. Thus no
abstract extension-independence condition is assumed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem regularPhysicalBoundaryForm_extension_ae
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖)
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (hUtrace : physicalTraceTwo D U = physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc F))
    (hVtrace : physicalTraceTwo D V = physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc H))
    (hU : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (hV : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM V))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F H =
      ⟪HilbertAffine.residualProjection (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)
        (SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM U))
          (by simpa only [map_zero, add_zero] using hU.2)),
        SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM V))
          (by simpa only [map_zero, add_zero] using hV.2)⟫_ℝ := by
  let M := SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
  let LF := regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F
  let LH := regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc H
  let QU := SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM U))
    (by simpa only [map_zero, add_zero] using hU.2)
  let QV := SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM V))
    (by simpa only [map_zero, add_zero] using hV.2)
  have hcanonF := quadraticField_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  have hcanonH := quadraticField_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow H
  have hresF := singular_quadraticField_residual_eq_of_physical_trace D hp hp2 γ a hγm ham hγnonneg
    (physicalCutoffHilbertLifting D χ hχ hχc F) U
    ((physicalBoundaryValueTwo_fractionalTraceTwo D (physicalCutoffHilbertLifting D χ hχ hχc F)).symm.trans hUtrace.symm)
    (zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F) hU
  have hresH := singular_quadraticField_residual_eq_of_physical_trace D hp hp2 γ a hγm ham hγnonneg
    (physicalCutoffHilbertLifting D χ hχ hχc H) V
    ((physicalBoundaryValueTwo_fractionalTraceTwo D (physicalCutoffHilbertLifting D χ hχ hχc H)).symm.trans hVtrace.symm)
    (zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow H) hV
  have hF : HilbertAffine.residualProjection M LF = HilbertAffine.residualProjection M QU :=
    (congrArg (HilbertAffine.residualProjection M) hcanonF).symm.trans hresF
  have hH : HilbertAffine.residualProjection M LH = HilbertAffine.residualProjection M QV :=
    (congrArg (HilbertAffine.residualProjection M) hcanonH).symm.trans hresH
  change ⟪HilbertAffine.residualProjection M LF, HilbertAffine.residualProjection M LH⟫_ℝ = _
  calc
    _ = ⟪HilbertAffine.residualProjection M QU, HilbertAffine.residualProjection M QV⟫_ℝ :=
      congrArg₂ (fun z w : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) => ⟪z, w⟫_ℝ) hF hH
    _ = _ := HilbertBoundary.projectedBoundaryForm_conormal M (ContinuousLinearMap.id ℝ _) QU QV

end WeightedCalderon.WeakProblem

end
