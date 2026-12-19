module
public import PhysicalInverseMetricMatrixConormal
public import PhysicalFamilyConormalTrace
/-! The actual inverse-principal matrix conormal factor and true family trace, including the density quotient in every dimension. Codex AI; original chart normals and true normal-curve derivative reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem matrixNormalPhysicalFluxFactor_smooth_positive
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E)) :
    ContDiffOn ℝ ∞ (matrixNormalPhysicalFluxFactor E A) E.source ∧
      ∀ z∈E.source,0 < matrixNormalPhysicalFluxFactor E A z := by
  have hg := matrixPrincipalMetric_smooth A hA
  have hRho : ContDiffOn ℝ ∞ (fun z => chartVolume (matrixPrincipalMetric A) (E z))
      E.source :=
    (contDiffOn_univ.mp (contDiffOn_metric_volume hg)).comp hE |>.contDiffOn
  have hPos (z : X (n+1)) : 0<chartVolume (matrixPrincipalMetric A) (E z) :=
    Real.sqrt_pos.mpr (hg.2 (E z) (mem_univ _)).det_pos
  have hFactor := normalMetricPhysicalFluxFactor_smooth_positive E hE hEi
    (matrixPrincipalMetric A) hG
  exact ⟨(hRho.inv (fun z _ => (hPos z).ne')).mul hFactor.1,
    fun z hz => mul_pos (inv_pos.mpr (hPos z)) (hFactor.2 z hz)⟩

theorem physicalFamilyConormalTrace_eq_matrix_factor_normal
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock (0:Fin (n+1))
      (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (f : P × X (n+1) → ℝ) (hSlice : ∀ p,ContDiff ℝ ∞ (fun x => f (p,x)))
    {q : P × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    physicalFamilyConormalTrace D A E f q=
      -matrixNormalPhysicalFluxFactor E A
        (signedLayerCoordinates (q.2,0))*physicalFamilyNormalTrace E f q := by
  have hSideInv : ∀ x∈E.symm.source,
      x∈(D.carrier : Set (X (n+1))) ↔ 0<E.symm x 0 := by
    intro x hx
    simpa only [E.right_inv hx] using hSide (E.symm x) (E.map_target hx)
  have hFront := inverse_chart_face_mem_frontier
    (D.carrier : Set (X (n+1))) E.symm 0 hSideInv
      (signedLayerCoordinates (q.2,0)) ⟨hq,signedLayerCoordinates_height (q.2,0)⟩
  have H := actual_matrix_inverse_normal_chart_flux D A hA E hE hEi hG hN hSide
    (fun x => f (q.1,x)) (hSlice q.1) (E (signedLayerCoordinates (q.2,0)))
    (E.map_source hq) hFront
  rw [E.left_inv hq,coordDeriv_signed_normal_eq_curve_trace E hE _ (hSlice q.1)] at H
  exact H


end WeightedCalderon.GreenSource
