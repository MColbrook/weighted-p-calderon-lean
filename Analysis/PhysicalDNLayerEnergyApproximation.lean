module
public import SourcePhysicalLayerForcing
public import MatrixPhysicalTrialEnergy

/-! The ACTUAL physical H1/2 DN energy of the two genuine compact trial
components differs from their actual matrix-gradient lift energy by the
constructed unshifted source correction. Compact SPD positivity derives
the coefficient ellipticity; no solver/coercivity or energy-error witness
is an input. The second theorem is a structural use of the actual forcing
bounds, which the source-only layer factory has already proved.
New Codex AI; actual physical trace, matrix inverse,
source/correction and Mathlib absolute-value algebra attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalComplexEnergyDim : Fact (0 < m+1) := ⟨by omega⟩
local instance physicalComplexEnergyExponent : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def physicalComplexMatrixDN (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A) {α : ℝ}
    (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) : ℝ :=
  let Q := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
  let r := physicalFractionalTraceTwo D (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))
  let s := physicalFractionalTraceTwo D (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))
  Q r r + Q s s

def physicalComplexMatrixLiftEnergy (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) : ℝ :=
  let E := nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
  let r := compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM)
  let s := compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM)
  E r r + E s s

theorem exists_physicalComplexMatrixDN_trial_error
    (D : SmoothBoundedDomain (m+1)) (A : CalderonN.MetricField (m+1))
    (hA : CalderonN.SmoothMetric univ A) :
    ∃ (α : ℝ) (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α),
      ∃ S : ℝ,0 ≤ S ∧ ∀ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
        |physicalComplexMatrixDN D A hA hEll φ-physicalComplexMatrixLiftEnergy D A hA φ| ≤
          S*(‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
              (physicalComplexTrialComponent φ Complex.reCLM)‖^2+
            ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
              (physicalComplexTrialComponent φ Complex.imCLM)‖^2) := by
  obtain ⟨α,hα⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D A hA 1
  have hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α := hα
  obtain ⟨S,hS,hEstimate⟩ := exists_matrixPhysicalBoundaryForm_trial_residual_bound D A hA hEll
  refine ⟨α,hEll,S,hS,?_⟩
  intro φ
  let r := physicalComplexTrialComponent φ Complex.reCLM
  let s := physicalComplexTrialComponent φ Complex.imCLM
  let Q (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :=
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hEll
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))
  let E (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :=
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
      (compactBoundaryLift D ψ) (compactBoundaryLift D ψ)
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
  have hr : |Q r-E r| ≤ S*‖F r‖*‖F r‖ := hEstimate r r
  have hs : |Q s-E s| ≤ S*‖F s‖*‖F s‖ := hEstimate s s
  change |(Q r+Q s)-(E r+E s)| ≤ S*(‖F r‖^2+‖F s‖^2)
  calc
    _ = |(Q r-E r)+(Q s-E s)| := congrArg abs (by ring)
    _ ≤ |Q r-E r|+|Q s-E s| := abs_add_le _ _
    _ ≤ S*‖F r‖*‖F r‖+S*‖F s‖*‖F s‖ := add_le_add hr hs
    _ = _ := by ring

theorem exists_physicalComplexMatrixDN_scaled_trial_error
    (D : SmoothBoundedDomain (m+1)) (A : CalderonN.MetricField (m+1))
    (hA : CalderonN.SmoothMetric univ A) :
    ∃ (α : ℝ) (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α),
      ∃ S : ℝ,0 ≤ S ∧ ∀ (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) (C : ℝ),0 ≤ C →
        ∀ (M : ℕ) (h : ℝ),0 < h →
        ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA (physicalComplexTrialComponent φ Complex.reCLM)‖ ≤ C*h^(M-1) →
        ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA (physicalComplexTrialComponent φ Complex.imCLM)‖ ≤ C*h^(M-1) →
        |physicalComplexMatrixDN D A hA hEll φ-physicalComplexMatrixLiftEnergy D A hA φ| ≤
          S*C^2*h^(2*(M-1)) := by
  obtain ⟨α,hEll,S,hS,hEst⟩ := exists_physicalComplexMatrixDN_trial_error D A hA
  refine ⟨α,hEll,2*S,by positivity,?_⟩
  intro φ C hC M h hh hr hs
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
  let r := physicalComplexTrialComponent φ Complex.reCLM
  let s := physicalComplexTrialComponent φ Complex.imCLM
  have hu : 0 ≤ C*h^(M-1) := mul_nonneg hC (pow_nonneg hh.le _)
  have hrr : ‖F r‖*‖F r‖ ≤ (C*h^(M-1))*(C*h^(M-1)) :=
    mul_le_mul hr hr (norm_nonneg _) hu
  have hss : ‖F s‖*‖F s‖ ≤ (C*h^(M-1))*(C*h^(M-1)) :=
    mul_le_mul hs hs (norm_nonneg _) hu
  calc
    _ ≤ S*(‖F r‖^2+‖F s‖^2) := hEst φ
    _ ≤ S*((C*h^(M-1))*(C*h^(M-1))+(C*h^(M-1))*(C*h^(M-1))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hrr,hss]) hS
    _ = (2*S)*C^2*h^(2*(M-1)) := by
      rw [Nat.mul_comm 2 (M-1),pow_mul]
      ring

end WeightedCalderon.GreenSource
