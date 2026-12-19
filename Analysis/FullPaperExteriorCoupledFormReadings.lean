module
public import production_contract_full.CoupledExteriorHilbertVocabulary
public import FullPaperWeightedPairHilbertEquivalence
public import FullPaperH01SourceBridge
public import ExteriorMetricFormTransport
public import ExteriorInnerLifting
public import FullPaperMatrixSourceBridge
/-! Literal metric-energy and SAME native inner-lift readings on the
full constructed jet Hilbert model. All classical derivatives are actual
stored weak-jet readings; no extra derivative or form certificate is assumed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.GreenSource
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local instance : Fact (1≤ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem exteriorJetSpace_isOuterJetModel (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) :
    IsOuterJetModel Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S) :=
  mem_exteriorJetSpace_iff Ω A S

theorem outerJetReadout_eq_actual (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (hJ : IsOuterJetModel Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S))
    (U : (exteriorJetSpace Ω A S).toSubmodule) :
    outerJetReadout Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S) hJ U=
      exteriorJetReadout Ω A S U := by
  apply Subtype.ext
  rfl

theorem exterior_matrix_form_eq_pure_jet_energy (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hC : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff g x i j)
    (U V : (exteriorJetSpace Ω A S).toSubmodule) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    Integrable (matrixPairDensity (metricConductivity g)
      (h1Gradient (exteriorJetReadout Ω A S U))
      (h1Gradient (exteriorJetReadout Ω A S V))) (domainMeasure Ω) ∧
    exteriorMatrixForm Ω S C ((nativeExteriorJetEquiv Ω A S).symm U)
      ((nativeExteriorJetEquiv Ω A S).symm V)=
      ∫ x,matrixPairDensity (metricConductivity g)
        (h1Gradient (exteriorJetReadout Ω A S U))
        (h1Gradient (exteriorJetReadout Ω A S V)) x ∂domainMeasure Ω := by
  letI := A
  let u := (nativeExteriorJetEquiv Ω A S).symm U
  let v := (nativeExteriorJetEquiv Ω A S).symm V
  have hU := h1Gradient_eq_native_ae (exteriorJetReadout Ω A S U)
  have hV := h1Gradient_eq_native_ae (exteriorJetReadout Ω A S V)
  rw [toNativeHk_exteriorJetReadout] at hU hV
  have hAE : physicalH1MetricDirichletDensity g u.val v.val=ᵐ[domainMeasure Ω]
      matrixPairDensity (metricConductivity g)
        (h1Gradient (exteriorJetReadout Ω A S U))
        (h1Gradient (exteriorJetReadout Ω A S V)) := by
    filter_upwards [hU,hV] with x hx hy
    simp only [matrixPairDensity,physicalH1MetricDirichletDensity,
      metricConductivity_eq_source,hx,hy,u,v]
  have h := exteriorMatrixForm_physical_metric_integral Ω S g C hC u v
  exact ⟨h.1.congr hAE,h.2.trans (integral_congr_ae hAE)⟩

theorem boundaryLift_nativeInner_jetReadout (D : SmoothBoundedDomain (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (U : (exteriorJetSpace Ω A S).toSubmodule) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    boundaryLiftOfNative D K (nativeInnerH12Trace D Ω A (exteriorJetReadout Ω A S U))=
      K (exteriorInnerTrace (toSourceDomain D) Ω S ((nativeExteriorJetEquiv Ω A S).symm U)) := by
  letI := A
  unfold boundaryLiftOfNative
  rw [boundaryH12NativeDatum_nativeInnerH12Trace,toNativeHk_exteriorJetReadout]
  rfl

end PalomarPaper
