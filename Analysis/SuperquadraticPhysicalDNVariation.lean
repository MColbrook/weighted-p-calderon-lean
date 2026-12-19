module

public import SuperquadraticPhysicalBoundary
public import PhysicalLowerDirection
public import NonlinearDNEnergyVariation

/-!
# Actual superquadratic physical boundary form equals nonlinear DN variation

A genuine nonlinear fractional-boundary datum has a genuine H1 extension by
finite-volume exponent restriction. Its actual physical H^(1/2) trace is
constructed by the proved fractional trace operator. The original Lp and L2
square-root tensor fields agree a.e.; physical extension independence then
identifies the bounded physical boundary form with the exact quadratic
value determined by the actual nonlinear DN energy limit.
The fixed background bound is displayed as a hypothesis of this step.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

/-- Genuine bounded H1 lift of a nonlinear fractional boundary datum, p>2. -/
def physicalHigherHilbertLift (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) :
    BoundaryData D p →L[ℝ] H¹((D.carrier : Set (Space (m + 1)))) :=
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  (lowerExponentOfFiniteMeasureCLM (p := ENNReal.ofReal p) (q := (2 : ENNReal))
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.le)).comp
      (boundaryLifting D (lt_trans (by norm_num) hp))

/-- Actual physical H^(1/2) trace of the very same higher-exponent lift. -/
def physicalHigherBoundaryEmbedding (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) :
    BoundaryData D p →L[ℝ] BoundaryData D 2 :=
  (physicalFractionalTraceTwo D).comp (physicalHigherHilbertLift D hp)

theorem superquadratic_tensor_higher_lift
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N) (H : BoundaryData D p) :
    superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound
      (wkpGradientCLM (physicalHigherHilbertLift D hp H)) =
        tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (boundaryGradientLifting D (lt_trans (by norm_num) hp) H) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  have hgrad := lowerExponent_gradient_ae (Ω := D.carrier)
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.le)
      (boundaryLifting D (lt_trans (by norm_num) hp) H)
  apply Lp.ext
  filter_upwards [coeFn_superquadraticTensorSqrtLpTwo D hp.le C N hC hN γ a hγm ha.aestronglyMeasurable
      hγnonneg hγhi haBound (wkpGradientCLM (physicalHigherHilbertLift D hp H)),
    coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (boundaryGradientLifting D (lt_trans (by norm_num) hp) H),
    hgrad] with x hTx hLx hgx
  exact hTx.trans ((congrArg (fun z => tensorSqrt p (γ x) (a x) z) hgx).trans hLx.symm)

theorem superquadraticPhysicalBoundaryForm_self_higher
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (N : ℝ) (hN : 0 ≤ N) (hgBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖g x‖ ≤ N)
    (H : BoundaryData D p) :
    superquadraticPhysicalBoundaryForm D hp (coefficientBound D hγ) N (coefficientBound_nonneg D hγ) hN γ g
      hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ) (coefficientBound_upper D hγ)
      hu.2.1.gradient_memLp hgBound (physicalHigherBoundaryEmbedding D hp H) (physicalHigherBoundaryEmbedding D hp H) =
        superquadraticBoundaryQ D hp hγ hu H := by
  let U := physicalHigherHilbertLift D hp H
  let F := physicalHigherBoundaryEmbedding D hp H
  have htrace : physicalTraceTwo D (physicalHilbertLifting D F) = physicalTraceTwo D U := by
    rw [physicalTraceTwo_lifting]
    exact physicalBoundaryValueTwo_fractionalTraceTwo D U
  have hres := superquadratic_residualGradient_eq_of_trace_eq D hp (coefficientBound D hγ) N
    (coefficientBound_nonneg D hγ) hN γ g hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ)
    (coefficientBound_upper D hγ) hu.2.1.gradient_memLp hgBound (physicalHilbertLifting D F) U htrace
  unfold superquadraticPhysicalBoundaryForm HilbertBoundary.projectedBoundaryForm
  rw [HilbertBoundary.boundaryForm_self]
  change ‖HilbertAffine.residualProjection _
    (superquadraticTensorSqrtLpTwo p (coefficientBound D hγ) N hp.le (coefficientBound_nonneg D hγ) hN γ g
      hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ)
      (coefficientBound_upper D hγ) hgBound (wkpGradientCLM (physicalHilbertLifting D F)))‖ ^ 2 = _
  refine (congrArg (fun z => ‖z‖ ^ 2) hres).trans ?_
  have hT := superquadratic_tensor_higher_lift D hp (coefficientBound D hγ) N (coefficientBound_nonneg D hγ) hN
    γ g hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ) (coefficientBound_upper D hγ)
      hu.2.1.gradient_memLp hgBound H
  exact congrArg (fun b : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) =>
    ‖HilbertAffine.residualProjection
      (WeightedCompletion.weightedGradientClosure (coefficientBound D hγ) hp (coefficientBound_nonneg D hγ)
        γ g hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ) (coefficientBound_upper D hγ)
          hu.2.1.gradient_memLp) b‖ ^ 2) hT

theorem tendsto_physical_superquadraticDN_energy_second_variation
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 2 < p)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F H : BoundaryData D p) (hF : geometricTrace D hu.2.1 = boundaryValue D F)
    (N : ℝ) (hN : 0 ≤ N) (hgBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖g x‖ ≤ N) :
    Tendsto (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hu.1 γ hγ (F + t • H) -
        nonlinearBoundaryEnergy D hn hu.1 γ hγ F - t * nonlinearDN D hn hu.1 γ hγ F H))
      (𝓝[≠] 0) (𝓝 (superquadraticPhysicalBoundaryForm D hp (coefficientBound D hγ) N
        (coefficientBound_nonneg D hγ) hN γ g hγ.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ)
        (coefficientBound_upper D hγ) hu.2.1.gradient_memLp hgBound
        (physicalHigherBoundaryEmbedding D hp H) (physicalHigherBoundaryEmbedding D hp H))) := by
  rw [superquadraticPhysicalBoundaryForm_self_higher]
  exact tendsto_nonlinearDN_boundary_energy_second_variation D hn hp hγ hu F H hF

end WeightedCalderon.WeakProblem

end
