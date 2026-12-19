module
public import MatrixPhysicalBoundaryForm

/-! A genuine PHYSICAL smooth-SPD trial-energy identity and residual bound.
The correction is the CONSTRUCTED unshifted matrix Dirichlet inverse on
the actual bounded domain. Its actual L2 operator norm constructs the
constant before ALL compact ambient trial functions. No native manifold,
DirichletData identification, matched boundary jets, assumed energy
asymptotic, or residual estimate is supplied. This is the first physical
boundary-wave comparison ingredient; no wave expansion is proved here.
New Codex AI assembly, reusing the attributed
actual native matrix energy, source inverse and physical fractional DN
proofs in the imports. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem matrixPhysicalBoundaryForm_trial_energy
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (compactBoundaryLift D φ) (compactBoundaryLift D ψ)-
      ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ,
        baseCoordCLM (matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ))⟫_ℝ :=
  (matrixPhysicalBoundaryForm_compact_lifts D G hG hA φ ψ).trans
    (matrixBoundaryDirichletState_energy D G hG hA φ ψ)

 theorem exists_matrixPhysicalBoundaryForm_trial_residual_bound
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      |matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
          (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
        nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
          (compactBoundaryLift D φ) (compactBoundaryLift D ψ)| ≤
        C*‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ‖*
          ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ‖ := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded A hA
  let B := baseCoordCLM.comp S
  refine ⟨‖B‖,norm_nonneg _,?_⟩
  intro φ ψ
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
  have hid := matrixPhysicalBoundaryForm_trial_energy D G hG hA φ ψ
  have heq :
      matrixPhysicalBoundaryForm D A hA
          (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
          (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
        nativeH1MatrixEnergy A (compactBoundaryLift D φ) (compactBoundaryLift D ψ)=
        -⟪F φ,B (F ψ)⟫_ℝ := by
    change _ = _-⟪F φ,B (F ψ)⟫_ℝ at hid
    linarith
  change |matrixPhysicalBoundaryForm D A hA
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
    nativeH1MatrixEnergy A (compactBoundaryLift D φ) (compactBoundaryLift D ψ)| ≤
      ‖B‖*‖F φ‖*‖F ψ‖
  rw [heq,abs_neg]
  calc
    _ = ‖⟪F φ,B (F ψ)⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖F φ‖*‖B (F ψ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖F φ‖*(‖B‖*‖F ψ‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm (F ψ)) (norm_nonneg _)
    _ = _ := by ring

end WeightedCalderon.GreenSource
