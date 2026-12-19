module
public import FullPaperNoncriticalWeightedSpaceReduction
public import FullPaperNoncriticalBoundaryFormReduction
public import FullPaperNoncriticalVariationCostBridge
public import OriginalNoncriticalSmoothTensorSource
/-! Source-only literal reduction in manuscript 426--432.
The original weak solution constructs its ambient smooth scalar and global
SPD tensor matching the ENTIRE closure. Exact M/H01 and V/H01 statements
and the SAME full variation/preceding form are retained. Every genuine
global smooth matching matrix model has the same usual full rough DN form.
No smooth model, range equality, solution or trace certificate is input.
Codex AI; attributed source regularity and exact
uniform variational/trace/range identities are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.CriticalRegularity WeightedCalderon.ConductivityMetric
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem noncritical_preceding_form_is_matrix {m : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hne : p≠2)
    (gamma f0 : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsNoncriticalPrecedingBoundaryForm D p gamma f0 a B)
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (hMatch : EqOn A (PalomarPaper.linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1)))) :
    IsMatrixBoundaryForm D A B := by
  rcases hB with hWeighted | ⟨hp2,hFull⟩ | ⟨_hp2,O,eta,hO,hEta,hOne,hLocal⟩
  · exact noncritical_weighted_boundary_form_is_matrix
      D hp hne gamma a hgamma ha hNon B hWeighted A hA hMatch
  · have hg := (smoothWeight_iff_source D.carrier gamma).mp hgamma
    let atlas := sourceSmoothBoundaryAtlas D
    let hBound := hFull.1 atlas
    have hPull := full_weighted_variation_native_form
      D hp2 gamma a hg ha f0 B hFull
    obtain ⟨alpha,hUE,hMat⟩ :=
      actual_superquadratic_DATA_eq_matrix_noncritical
        D hp2 gamma a hg ha hNon A hA hMatch
    let Q := matrixPhysicalBoundaryForm (toSourceDomain D)
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE
    have hEq : nativeBoundaryH12FormPullback D atlas B hBound=Q := hPull.trans hMat
    apply isMatrixBoundaryForm_congr D A (boundaryH12FormOfNative D Q) B
      (matrixPhysicalBoundaryForm_is_matrix_boundary_form D A hA hUE)
    intro f g hf hgg
    rw [←hEq,boundaryH12FormOfNative_pullback D atlas B hBound f g hf hgg]
  · exact noncritical_weighted_boundary_form_is_matrix D hp hne gamma a
      hgamma ha hNon B
      (localized_whole_variation_is_weighted_form
        D p gamma f0 a hNon O hO eta hEta hOne B hLocal) A hA hMatch

theorem noncritical_boundary_reduction : NoncriticalBoundaryReduction := by
  intro m D hn p hp hne gamma hgamma f0 hf0 u a hWeak hTrace ha hNon
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hg := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  obtain ⟨psi,O,A,c,hPsi,hPsiC,hFace,hGradClosed,hPsiU,hGradAE,hPsiWeak,hPsiTrace,
      _hO,_hClosureO,_hPsiNon,hA,hMatch,_hc,_hEll,_hGraph,_hData⟩ :=
    exists_original_everywhere_noncritical_smooth_scalar_and_tensor
      (toSourceDomain D) hn p hp gamma hg f0 hf0 u a
      ((weakSolution_iff_source D.carrier p gamma u a).mp hWeak)
      ((sameTrace_iff_source D.carrier p u f0 a (gradient f0)).mp hTrace) ha hNon
  refine ⟨psi,A,hPsi,hPsiC,hFace,hPsiU,hGradAE,hGradClosed,
    (weakSolution_iff_source D.carrier p gamma psi (gradient psi)).mpr hPsiWeak,
    (sameTrace_iff_source D.carrier p psi f0 (gradient psi) (gradient f0)).mpr hPsiTrace,
    hA,hMatch,noncritical_Hilbert_reduction D p hp gamma a hgamma ha hNon,
    exists_usual_matrix_boundary_form D A hA,?_⟩
  intro B hB A' hA' hMatch'
  exact noncritical_preceding_form_is_matrix D hp hne gamma f0 a hgamma ha hNon
    B hB A' hA' hMatch'

end PalomarPaper
end
