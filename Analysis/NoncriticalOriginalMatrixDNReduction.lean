module
public import NoncriticalPhysicalMatrixDN
public import GlobalTensorSobolevData
public import LinearizedConductivityMetric
public import CompactBackgroundBounds
public import PhysicalBoundaryFormNumericalIndependence
public import SingularFullBoundaryRegularCutoff
public import PhysicalSingularDNVariation

/- Natural globally noncritical reduction. Compactness constructs the true
global coefficient/gradient bounds; the given genuine smooth SPD model
constructs its native ellipticity witness. No solution, range or trace
identification is supplied as a certificate. The singular cutoff may have
its ORIGINAL collar floor, which need not be the global minimum.
Codex AI, reusing attributed compact bounds,
uniform weighted/H01 identifications and native Dirichlet forms. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal
open WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem globalSmoothTensorGraph_linearized_coefficient_ae
    (D : SmoothBoundedDomain (m+1)) (gamma : Space (m+1) → ℝ)
    (a : Space (m+1) → Space (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (hMatch : EqOn A (linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1)))) :
    ∀ i j,(w1MatrixBase (globalSmoothTensorGraph D A hA 1) i j :
        Space (m+1) → ℝ) =ᵐ[domainMeasure D.carrier]
      coefficient p gamma a i j := by
  intro i j
  have hBase : (w1MatrixBase (globalSmoothTensorGraph D A hA 1) i j :
      Space (m+1) → ℝ) =ᵐ[domainMeasure D.carrier] fun x => A x i j := by
    simpa only [w1MatrixBase,wkpBaseCoordinateCLM_apply,
      WeakProblem.domainMeasure,SobolevSpace.domainMeasure,WeakProblem.Space] using
      globalSmoothTensorGraph_base_ae D A hA 1 i j
  apply hBase.trans
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hMatch hx)

theorem superquadraticPhysicalBoundaryForm_eq_matrix_of_continuous_noncritical
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (hMatch : EqOn A (linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1))))
    (C N : ℝ) (hC : 0≤C) (hN : 0≤N)
    (hgm : AEStronglyMeasurable gamma (domainMeasure D.carrier))
    (hgNonneg : ∀ᵐ x ∂domainMeasure D.carrier,0≤gamma x)
    (hgHi : ∀ᵐ x ∂domainMeasure D.carrier,gamma x≤C)
    (haLp : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haHi : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N) :
    ∃ alpha : ℝ,∃ hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) alpha,
      superquadraticPhysicalBoundaryForm D hp C N hC hN gamma a hgm
        hgNonneg hgHi haLp haHi =
      matrixPhysicalBoundaryForm D
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE := by
  obtain ⟨c0,C0,d0,N0,hc0,hC0,hd0,hN0,hgm0,ham0,hLo0,hHi0,haLo0,haHi0⟩ :=
    exists_uniform_nondegenerate_background_bounds D gamma a hgamma ha hNon
  obtain ⟨alpha,hUE⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D A hA 1
  refine ⟨alpha,hUE,?_⟩
  have hNum := superquadraticPhysicalBoundaryForm_numerical_witness_independent
    D hp gamma a hgm hgNonneg haLp C N C0 N0 hC hN hC0 hN0.le
      hgHi haHi hHi0 haHi0
  apply hNum.trans
  exact superquadraticPhysicalBoundaryForm_eq_matrixPhysicalBoundaryForm
    D (lt_trans (by norm_num : (1 : ℝ)<2) hp)
      c0 C0 d0 N0 hc0 hC0 hd0 hN0 gamma a hgm ham0
      hLo0 hHi0 haLo0 haHi0
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
      (globalSmoothTensorGraph_linearized_coefficient_ae D gamma a A hA hMatch)
      hp haLp

theorem regularPhysicalBoundaryForm_eq_matrix_of_continuous_noncritical
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (hMatch : EqOn A (linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1))))
    (C delta : ℝ) (hC : 0≤C) (hdelta : 0<delta)
    (hgm : AEStronglyMeasurable gamma (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hgNonneg : ∀ᵐ x ∂domainMeasure D.carrier,0≤gamma x)
    (hgHi : ∀ᵐ x ∂domainMeasure D.carrier,gamma x≤C)
    (chi : Space (m+1) → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hWindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport chi → delta≤‖a x‖)
    (hOne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),chi x=1) :
    ∃ alpha : ℝ,∃ hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) alpha,
      regularPhysicalBoundaryForm D hp hp2 C delta hC hdelta gamma a hgm ham
        hgNonneg hgHi chi hchi hchic =
      matrixPhysicalBoundaryForm D
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE := by
  obtain ⟨c0,C0,d0,N0,hc0,hC0,hd0,hN0,hgm0,ham0,hLo0,hHi0,haLo0,haHi0⟩ :=
    exists_uniform_nondegenerate_background_bounds D gamma a hgamma ha hNon
  obtain ⟨alpha,hUE⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D A hA 1
  refine ⟨alpha,hUE,?_⟩
  have hNum := regularPhysicalBoundaryForm_upper_witness_independent
    D hp hp2 gamma a hgm ham hgNonneg C C0 delta hC hC0 hdelta hgHi hHi0
      chi hchi hchic
  have hBand := regularPhysicalBoundaryForm_eq_of_one_on_frontier_ae
    D hp hp2 C0 delta d0 hC0 hdelta hd0 gamma a hgm ham hgNonneg hHi0
      chi chi hchi hchi hchic hchic hWindow
      (haLo0.mono (fun _ hx _ => hx)) hOne hOne
  apply hNum.trans
  apply hBand.trans
  exact regularPhysicalBoundaryForm_eq_matrixPhysicalBoundaryForm
    D hp c0 C0 d0 N0 hc0 hC0 hd0 hN0 gamma a hgm ham
      hLo0 hHi0 haLo0 haHi0
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
      (globalSmoothTensorGraph_linearized_coefficient_ae D gamma a A hA hMatch)
      hp2 chi hchi hchic hOne

theorem singularPhysicalDNForm_eq_matrix_of_continuous_noncritical
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {gamma u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (hu : IsWeakSolution D.carrier p gamma u a)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (hMatch : EqOn A (linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1))))
    (delta : ℝ) (hdelta : 0<delta)
    (chi : Space (m+1) → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hWindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport chi → delta≤‖a x‖)
    (hOne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),chi x=1) :
    ∃ alpha : ℝ,∃ hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) alpha,
      singularPhysicalDNForm D hp hp2 hgamma hu delta hdelta chi hchi hchic =
      matrixPhysicalBoundaryForm D
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE := by
  exact regularPhysicalBoundaryForm_eq_matrix_of_continuous_noncritical
    D hp hp2 gamma a hgamma ha hNon A hA hMatch
      (coefficientBound D hgamma) delta (coefficientBound_nonneg D hgamma) hdelta
      hgamma.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable
      ((smoothWeight_positive_ae_for_variation D hgamma).mono (fun _ hx => hx.le))
      (coefficientBound_upper D hgamma) chi hchi hchic hWindow hOne

end WeightedCalderon.GreenSource
end
