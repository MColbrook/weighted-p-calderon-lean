module
public import ActualSuperquadraticDataForm
public import CompactBoundaryTraceDensity
public import DensePhysicalTestPolarization
/-! ONLY real smooth quadratic measurements determine the whole actual DATA.
The quadratic value is the literal squared Hilbert affine minimum in the
original W01p weighted-gradient closure, using the genuine smooth lift.
Actual H1 extension independence identifies this value with the operator;
proved compact-smooth trace density and real polarization then identify
ALL physical H1/2 data. No all-rough-direction hypothesis is substituted.
Codex AI; attributed original weighted closure, physical trace/lift,
Hilbert minimum and smooth density proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.HilbertBoundary
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem actualSuperquadraticDataForm_self_compact_smooth_minimum
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : X → ℝ) (a : X → X) (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ)) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let M := WeightedCompletion.weightedGradientClosure b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    let T := superquadraticTensorSqrtLpTwo p b.upper b.radius hp.le b.upper_nonneg
      b.radius_pos.le γ a b.weight_measurable b.field_memLp.aestronglyMeasurable
      b.weight_nonneg b.weight_upper b.field_upper_ae
    actualSuperquadraticDataForm D hp γ a hγ ha
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ)) =
      ‖HilbertAffine.residualProjection M (T (wkpGradientCLM (compactBoundaryLift D φ)))‖^2 := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let M := WeightedCompletion.weightedGradientClosure b.upper hp b.upper_nonneg γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
  let T := superquadraticTensorSqrtLpTwo p b.upper b.radius hp.le b.upper_nonneg
    b.radius_pos.le γ a b.weight_measurable b.field_memLp.aestronglyMeasurable
    b.weight_nonneg b.weight_upper b.field_upper_ae
  let U := compactBoundaryLift D φ
  let F := physicalFractionalTraceTwo D U
  have hTrace : physicalTraceTwo D (physicalHilbertLifting D F) = physicalTraceTwo D U :=
    (physicalTraceTwo_lifting D F).trans (physicalBoundaryValueTwo_fractionalTraceTwo D U)
  have hRes := superquadratic_residualGradient_eq_of_trace_eq D hp
    b.upper b.radius b.upper_nonneg b.radius_pos.le γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp b.field_upper_ae
      (physicalHilbertLifting D F) U hTrace
  change boundaryForm ((HilbertAffine.residualProjection M).comp
    (superquadraticPhysicalTensorLift D hp b.upper b.radius b.upper_nonneg b.radius_pos.le
      γ a b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
      b.field_upper_ae)) F F = _
  rw [boundaryForm_self]
  exact congrArg (fun z => ‖z‖^2) hRes

theorem actualSuperquadraticDataForm_eq_of_smooth_weighted_minima
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ1 γ2 : X → ℝ) (a1 a2 : X → X)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (hQ :
      let b1 := actualContinuousSourceBounds D p γ1 a1 hγ1 ha1
      let b2 := actualContinuousSourceBounds D p γ2 a2 hγ2 ha2
      let M1 := WeightedCompletion.weightedGradientClosure b1.upper hp b1.upper_nonneg γ1 a1
        b1.weight_measurable b1.weight_nonneg b1.weight_upper b1.field_memLp
      let M2 := WeightedCompletion.weightedGradientClosure b2.upper hp b2.upper_nonneg γ2 a2
        b2.weight_measurable b2.weight_nonneg b2.weight_upper b2.field_memLp
      let T1 := superquadraticTensorSqrtLpTwo p b1.upper b1.radius hp.le b1.upper_nonneg
        b1.radius_pos.le γ1 a1 b1.weight_measurable b1.field_memLp.aestronglyMeasurable
        b1.weight_nonneg b1.weight_upper b1.field_upper_ae
      let T2 := superquadraticTensorSqrtLpTwo p b2.upper b2.radius hp.le b2.upper_nonneg
        b2.radius_pos.le γ2 a2 b2.weight_measurable b2.field_memLp.aestronglyMeasurable
        b2.weight_nonneg b2.weight_upper b2.field_upper_ae
      ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ),
        ‖HilbertAffine.residualProjection M1 (T1 (wkpGradientCLM (compactBoundaryLift D φ)))‖^2 =
        ‖HilbertAffine.residualProjection M2 (T2 (wkpGradientCLM (compactBoundaryLift D φ)))‖^2) :
    actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1 =
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2 := by
  let b1 := actualContinuousSourceBounds D p γ1 a1 hγ1 ha1
  let b2 := actualContinuousSourceBounds D p γ2 a2 hγ2 ha2
  apply eq_of_symmetric_diagonal_eq_on_arbitrary_denseRange
    (actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1)
    (actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2)
    (superquadraticPhysicalBoundaryForm_symmetric D hp b1.upper b1.radius
      b1.upper_nonneg b1.radius_pos.le γ1 a1 b1.weight_measurable b1.weight_nonneg
      b1.weight_upper b1.field_memLp b1.field_upper_ae)
    (superquadraticPhysicalBoundaryForm_symmetric D hp b2.upper b2.radius
      b2.upper_nonneg b2.radius_pos.le γ2 a2 b2.weight_measurable b2.weight_nonneg
      b2.weight_upper b2.field_memLp b2.field_upper_ae)
    (fun φ => physicalFractionalTraceTwo D (compactBoundaryLift D φ))
    (denseRange_compactBoundaryFractionalTrace D)
  intro φ
  exact (actualSuperquadraticDataForm_self_compact_smooth_minimum D hp γ1 a1 hγ1 ha1 φ).trans
    ((hQ φ).trans
      (actualSuperquadraticDataForm_self_compact_smooth_minimum D hp γ2 a2 hγ2 ha2 φ).symm)

end WeightedCalderon.SuperquadraticSource
