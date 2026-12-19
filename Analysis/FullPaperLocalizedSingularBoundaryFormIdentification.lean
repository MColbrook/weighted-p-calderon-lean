module
public import FullPaperSingularPhysicalMinimum
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperBoundaryH12NativeFormPullback
public import PhysicalBoundaryFormLocalization
public import BoundaryLiftCutoffProduct
public import DensePhysicalTestPolarization
public import production_contract_full.SingularVariationStatements
public import ActualSuperquadraticDataForm
/-! The SAME localized singular variation form equals the actual regular
native form after a smaller genuine cutoff. Compact lifts are constructed
inside the original O; equality of actual minimum costs and true compact
trace density/polarization identify the ENTIRE localized native operator.
Codex AI, using attributed singular minimum, cutoff and trace proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem localized_singular_variation_native_form
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (f0 : Space (m+1)→ℝ) (O : Set (Space (m+1))) (eta : Space (m+1)→ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hVariation : HasLocalizedSingularBoundaryVariation D p γ f0 a O eta B)
    (A0 : SmoothBoundaryAtlas D)
    (theta chiWide : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (delta : ℝ) (hdelta : 0<delta)
    (hChiO : tsupport chiWide.toFun⊆O)
    (hChiOne : EqOn chiWide.toFun (fun _ => 1)
      (frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun))
    (hEtaOne : EqOn eta (fun _ => 1)
      (frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun))
    (hBand : ∀ x∈(D.carrier : Set (Space (m+1)))∩tsupport chiWide.toFun,
      delta≤‖a x‖) :
    let Ds := toSourceDomain D
    let b := actualContinuousSourceBounds Ds p γ a hγ ha
    physicalBoundaryLocalizeForm Ds theta
        (nativeBoundaryH12FormPullback D A0 B (hVariation.1 A0))=
      physicalBoundaryLocalizeForm Ds theta
        (regularPhysicalBoundaryForm Ds hp hp2 b.upper delta b.upper_nonneg hdelta
          γ a b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
          chiWide.toFun chiWide.contDiff chiWide.hasCompactSupport) := by
  intro Ds b
  let QB := nativeBoundaryH12FormPullback D A0 B (hVariation.1 A0)
  let QR := regularPhysicalBoundaryForm Ds hp hp2 b.upper delta
    b.upper_nonneg hdelta γ a b.weight_measurable b.field_measurable
    b.weight_nonneg b.weight_upper chiWide.toFun chiWide.contDiff chiWide.hasCompactSupport
  have hQRsym : ∀ F G,QR F G=QR G F := fun F G =>
    HilbertBoundary.boundaryForm_symmetric _ F G
  apply HilbertBoundary.eq_of_symmetric_diagonal_eq_on_arbitrary_denseRange
    (physicalBoundaryLocalizeForm Ds theta QB)
    (physicalBoundaryLocalizeForm Ds theta QR)
    (physicalBoundaryLocalizeForm_symmetric Ds theta QB
      (nativeBoundaryH12FormPullback_symmetric D A0 B (hVariation.1 A0)))
    (physicalBoundaryLocalizeForm_symmetric Ds theta QR hQRsym)
    (fun K => physicalFractionalTraceTwo Ds (compactBoundaryLift Ds K))
    (denseRange_compactBoundaryFractionalTrace Ds)
  intro K
  let TK := TestFunction.mul theta K
  let phi := TestFunction.mul chiWide TK
  let U := compactBoundaryLift Ds phi
  let F := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds TK)
  have hPhiSupport : tsupport phi.toFun⊆O :=
    tsupport_mul_subset_left.trans hChiO
  have hPhiBoundary : EqOn phi.toFun (fun x => eta x*TK x)
      (frontier (D.carrier : Set (Space (m+1)))) := by
    intro x hx
    by_cases hs : x∈tsupport theta.toFun
    · change chiWide.toFun x*(theta.toFun x*K.toFun x)=eta x*(theta.toFun x*K.toFun x)
      rw [hChiOne ⟨hx,hs⟩,hEtaOne ⟨hx,hs⟩]
    · have hz : theta.toFun x=0 := image_eq_zero_of_notMem_tsupport hs
      change chiWide.toFun x*(theta.toFun x*K.toFun x)=eta x*(theta.toFun x*K.toFun x)
      rw [hz,zero_mul,mul_zero,mul_zero]
  obtain ⟨r,W,_hm,_hc,_hf,_hSelf,hPureCost,_hRest⟩ :=
    (hVariation.2.2 TK).2 phi hPhiSupport hPhiBoundary
  have hLo : ∀ᵐ x∂domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hBound : ∀ᵐ x∂domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  have hWindow : ∀ᵐ x∂domainMeasure D.carrier,
      x∈tsupport chiWide.toFun → delta≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hs
    exact hBand x ⟨hx,hs⟩
  have hU := compact_regular_collar_lift_singular_admissible
    Ds hp hp2 b.upper b.upper_nonneg γ a b.weight_measurable b.field_measurable
    b.weight_nonneg b.weight_upper (tsupport chiWide.toFun) delta hdelta hBand phi
    (show tsupport phi.toFun⊆tsupport chiWide.toFun from tsupport_mul_subset_left)
  have hUtrace : physicalTraceTwo Ds U=
      physicalBoundaryValueTwo Ds
        (physicalBoundaryCutoff Ds chiWide.toFun chiWide.contDiff chiWide.hasCompactSupport F) := by
    rw [physicalBoundaryCutoff_fractional_lift_product]
    exact (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm
  obtain ⟨rN,_hrN,_hSelfN,hNativeCost,_hCross⟩ :=
    actual_singular_physical_minimum_and_conormal
      D hp hp2 b.lower b.radius b.upper delta b.lower_pos b.radius_pos
      b.upper_nonneg hdelta γ a b.weight_measurable b.field_measurable
      hLo b.weight_upper hBound chiWide.toFun chiWide.contDiff chiWide.hasCompactSupport
      hWindow F U hUtrace hU (gradient phi.toFun)
      (compactBoundaryLift_gradient_ae Ds phi)
  have hPull := boundaryH12FormOfNative_pullback D A0 B (hVariation.1 A0)
    (fun x => TK x.val) (fun x => TK x.val)
    (compact_ambient_memBoundaryH12 D TK) (compact_ambient_memBoundaryH12 D TK)
  have hPull' : QB F F=B (fun x => TK x.val) (fun x => TK x.val) := by
    simpa only [boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq]
      using! hPull
  let F0 := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds K)
  let TF0 := physicalBoundaryCutoff Ds theta.toFun theta.contDiff theta.hasCompactSupport F0
  change QB TF0 TF0=QR TF0 TF0
  have hTF : TF0=F := physicalBoundaryCutoff_fractional_lift_product Ds theta K
  rw [hTF]
  exact hPull'.trans (hPureCost.trans hNativeCost.symm)

end PalomarPaper
end
