module
public import PhysicalPoissonResponseSmoothness
public import PhysicalMatrixNormalDriftConormalTrace
/-! Actual full-family physical matrix conormal smoothness in all dimensions, using the exact density quotient. Codex AI; actual closed product trace calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalFamilyConormalTrace_matrix_contDiffOn_closure
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (f : X n × X (n+1) → ℝ)
    (hf : ContDiffOn ℝ ∞ f ((univ : Set (X n)) ×ˢ closure (D.carrier : Set (X (n+1)))))
    (hSlice : ∀ ν,ContDiff ℝ ∞ (fun x => f (ν,x))) :
    ContDiffOn ℝ ∞ (physicalFamilyConormalTrace D A E f)
      ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) := by
  obtain ⟨B,hB,hNormal⟩ := exists_closed_product_physical_normal_trace_jet_budget
    D E hE hSide (P := X n) (J := (∅ : Set (X n × X n))) isCompact_empty (empty_subset _) 0
  have hT := (hNormal f hf hSlice 0 0 le_rfl le_rfl (by simp)).1
  let Z := fun q : X n × X n => signedLayerCoordinates (q.2,(0:ℝ))
  have hZ : ContDiff ℝ ∞ Z :=
    signedLayerCoordinates.contDiff.comp (contDiff_snd.prodMk contDiff_const)
  have hc : ContDiffOn ℝ ∞ (fun q : X n × X n =>
      -matrixNormalPhysicalFluxFactor E A (Z q))
        ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) :=
    ((matrixNormalPhysicalFluxFactor_smooth_positive E hE hEi
      A hA hG).1.comp hZ.contDiffOn (fun q hq => hq.2)).neg
  apply (hc.mul hT).congr
  intro q hq
  exact physicalFamilyConormalTrace_eq_matrix_factor_normal D A hA E hE hEi hG hN hSide f hSlice hq.2


end WeightedCalderon.GreenSource
