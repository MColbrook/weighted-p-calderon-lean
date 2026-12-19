module
public import FullPaperMatrixBoundaryFormCongruence
public import FullPaperWeightedBoundaryFormSourceIdentification
public import NoncriticalOriginalMatrixDNReduction
/-! The SAME given preceding bounded weighted form is the usual full rough
matrix DN form whenever the original background is noncritical everywhere.
Both exponent ranges retain all H1/2 data and arbitrary genuine whole-frontier
cutoffs; no smoothing remainder is substituted for exact equality.
Codex AI; attributed canonical DATA, full trace density and uniform reductions. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open WeightedCalderon.PhysicalExterior WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem actual_superquadratic_DATA_eq_matrix_noncritical
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hg : WeakProblem.SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (hMatch : EqOn A (PalomarPaper.linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1)))) :
    ∃ alpha : ℝ,∃ hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) alpha,
      actualSuperquadraticDataForm (toSourceDomain D) hp gamma a hg ha=
        matrixPhysicalBoundaryForm (toSourceDomain D)
          (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE := by
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p gamma a hg ha
  obtain ⟨alpha,hUE,heq⟩ :=
    superquadraticPhysicalBoundaryForm_eq_matrix_of_continuous_noncritical
      Ds hp gamma a hg ha hNon A hA hMatch b.upper b.radius
      b.upper_nonneg b.radius_pos.le b.weight_measurable b.weight_nonneg
      b.weight_upper b.field_memLp b.field_upper_ae
  exact ⟨alpha,hUE,heq⟩

theorem actual_singular_DATA_eq_matrix_noncritical
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hg : WeakProblem.SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (hMatch : EqOn A (PalomarPaper.linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1)))) :
    ∃ alpha : ℝ,∃ hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) alpha,
      actualSingularDataForm (toSourceDomain D) hp hp2 gamma a hg ha
        (fun x hx => hNon x (frontier_subset_closure hx))=
        matrixPhysicalBoundaryForm (toSourceDomain D)
          (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE := by
  let Ds := toSourceDomain D
  let hne := fun x hx => hNon x (frontier_subset_closure hx)
  let b := actualContinuousSourceBounds Ds p gamma a hg ha
  let c := actualSingularExteriorCutoff Ds a ha hne
  have hData := actualSingularDataForm_eq_regular Ds hp hp2 gamma a hg ha hne
    c.lower c.lower_pos c.cutoff c.window c.one_frontier
  obtain ⟨alpha,hUE,heq⟩ :=
    regularPhysicalBoundaryForm_eq_matrix_of_continuous_noncritical
      Ds hp hp2 gamma a hg ha hNon A hA hMatch b.upper c.lower
      b.upper_nonneg c.lower_pos b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
      c.cutoff.hasCompactSupport c.window c.one_frontier
  exact ⟨alpha,hUE,hData.trans heq⟩

theorem noncritical_weighted_boundary_form_is_matrix
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hne : p≠2)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsWeightedBoundaryForm D p gamma a (fun _ => 1) B)
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (hMatch : EqOn A (PalomarPaper.linearizedConductivity p gamma a)
      (D.carrier : Set (Space (m+1)))) :
    IsMatrixBoundaryForm D A B := by
  have hg := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  by_cases hp2 : 2<p
  · obtain ⟨atlas,hBound,hPull⟩ :=
      native_superquadratic_form_of_pure_weighted_boundary_form D hp2 gamma a hg ha B hB
    obtain ⟨alpha,hUE,hMat⟩ :=
      actual_superquadratic_DATA_eq_matrix_noncritical D hp2 gamma a hg ha hNon A hA hMatch
    let Q := matrixPhysicalBoundaryForm (toSourceDomain D)
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE
    have hEq : nativeBoundaryH12FormPullback D atlas B hBound=Q := hPull.trans hMat
    apply isMatrixBoundaryForm_congr D A (boundaryH12FormOfNative D Q) B
      (matrixPhysicalBoundaryForm_is_matrix_boundary_form D A hA hUE)
    intro f g hf hgg
    rw [←hEq,boundaryH12FormOfNative_pullback D atlas B hBound f g hf hgg]
  · have hpLt : p<2 := lt_of_le_of_ne (le_of_not_gt hp2) hne
    let hFront := fun x hx => hNon x (frontier_subset_closure hx)
    obtain ⟨atlas,hBound,hPull⟩ :=
      native_singular_form_of_pure_weighted_boundary_form
        D hp hpLt gamma a hg ha hFront B hB
    obtain ⟨alpha,hUE,hMat⟩ :=
      actual_singular_DATA_eq_matrix_noncritical D hp hpLt gamma a hg ha hNon A hA hMatch
    let Q := matrixPhysicalBoundaryForm (toSourceDomain D)
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE
    have hEq : nativeBoundaryH12FormPullback D atlas B hBound=Q := hPull.trans hMat
    apply isMatrixBoundaryForm_congr D A (boundaryH12FormOfNative D Q) B
      (matrixPhysicalBoundaryForm_is_matrix_boundary_form D A hA hUE)
    intro f g hf hgg
    rw [←hEq,boundaryH12FormOfNative_pullback D atlas B hBound f g hf hgg]

end PalomarPaper
end
