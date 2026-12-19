module
public import FullPaperNativeBoundaryComparisonBridge
public import FullPaperLocalizedSingularBoundaryFormIdentification
public import ActualSingularDNSmoothingOperator
/-! The SAME partial-collar singular form and its full critical/finite-energy
class yield the ANY-comparison smoothing and complete common boundary symbol.
Only actual smaller collar cutoffs enter; eta is never assumed globally one. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem singular_variation_has_classical_boundary_comparison
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (f0 : Space (m+1)→ℝ) (O : Set (Space (m+1))) (hO : IsOpen O)
    (eta : Space (m+1)→ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hVariation : HasLocalizedSingularBoundaryVariation D p gamma f0 a O eta B) :
    HasClassicalBoundaryComparison D p gamma a B O eta := by
  let Ds := toSourceDomain D
  let A0 := sourceSmoothBoundaryAtlas D
  let hBound := hVariation.1 A0
  let T := nativeBoundaryH12FormPullback D A0 B hBound
  have hSym : ∀ F G,T F G=T G F :=
    nativeBoundaryH12FormPullback_symmetric D A0 B hBound
  have hEq : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
      B f g=boundaryH12FormOfNative D T f g := by
    intro f g hf hg
    exact (boundaryH12FormOfNative_pullback D A0 B hBound f g hf hg).symm
  apply classical_boundary_comparison_of_native_differences
    D p gamma a B O eta T hSym hEq
  intro A hA U hU hMatch theta hSupp hNon hEta
  have hMatchNative : EqOn A
      (fun x i j => LinearizedLocal.coefficient p gamma a i j x)
      ((D.carrier : Set (Space (m+1)))∩(U∩O)) := by
    intro x hx
    have hh := hMatch ⟨hx.1,hx.2.1⟩
    simpa only [linearizedConductivity_eq_source,
      ConductivityMetric.linearizedConductivity] using! hh
  obtain ⟨delta,V,hdelta,hV,hVU,hBand,alpha,hUE,chiWide,hChiV,hChiOne,
      K,hK,hKc,_hZero,hDiff,_hReading⟩ :=
    exists_actual_singular_DN_difference_full_smoothing_realization
      Ds hp hp2 gamma a hgamma ha (U∩O) (hU.inter hO) A hA hMatchNative
      theta hNon hSupp
  let b := actualContinuousSourceBounds Ds p gamma a hgamma ha
  let Qreg := regularPhysicalBoundaryForm Ds hp hp2 b.upper delta b.upper_nonneg hdelta
    gamma a b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
    chiWide.toFun chiWide.contDiff chiWide.hasCompactSupport
  let Qbar := matrixPhysicalBoundaryForm Ds
    (w1MatrixBase (globalSmoothTensorGraph Ds A hA 1)) hUE
  have hLocalized : physicalBoundaryLocalizeForm Ds theta T=
      physicalBoundaryLocalizeForm Ds theta Qreg :=
    localized_singular_variation_native_form D hp hp2 gamma a hgamma ha
      f0 O eta B hVariation A0 theta chiWide delta hdelta
      (fun x hx => (hVU (hChiV hx)).2) hChiOne hEta
      (fun x hx => hBand x ⟨hx.1,hChiV hx.2⟩)
  have hDifference : physicalBoundaryLocalizeForm Ds theta (T-Qbar)=
      physicalBoundaryLocalizeForm Ds theta (Qreg-Qbar) := by
    ext F G
    let M := physicalBoundaryCutoff Ds theta.toFun theta.contDiff theta.hasCompactSupport
    have he := congrArg (fun Q : BoundaryData Ds 2 →L[ℝ]
      StrongDual ℝ (BoundaryData Ds 2) => Q F G) hLocalized
    change T (M F) (M G)=Qreg (M F) (M G) at he
    change T (M F) (M G)-Qbar (M F) (M G)=Qreg (M F) (M G)-Qbar (M F) (M G)
    exact congrArg (fun t : ℝ => t-Qbar (M F) (M G)) he
  exact ⟨alpha,hUE,K,hK,hKc,hDifference.trans hDiff⟩

end PalomarPaper
end
