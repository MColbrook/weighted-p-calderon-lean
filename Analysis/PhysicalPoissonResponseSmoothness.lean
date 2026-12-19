module
public import ActualCanonicalPhysicalPlaneResponse

/-! Actual canonical solution/readout smoothness. Zero-order evaluation of the
proved closure jet family gives relative joint smoothness. The unconditional
smoothness part of the normal-trace theorem is used with its quantitative
compact set empty: its conclusion still covers the ENTIRE actual open face.
No boundary smoothness or symbol certificate is assumed.
Codex AI; actual within jets and normal chains reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalPoissonComponent_solution_relative_smooth
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (τ : X n × X (n+1) → ℂ) (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E τ L) :
    ContDiffOn ℝ ∞ (fun q : X n × X (n+1) => W.solution q.1 q.2)
      ((univ : Set (X n)) ×ˢ closure (D.carrier : Set (X (n+1)))) := by
  let J : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X (n+1)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => X (n+1)) ℝ (fun _ => 0)
  have hValue : ContDiffOn ℝ ∞ (fun z : X (n+1) × X n => W.solution z.2 z.1)
      (closure (D.carrier : Set (X (n+1))) ×ˢ (univ : Set (X n))) := by
    simpa only [Function.comp_def,J,ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply,TestFunction.toFun_eq_coe] using
        J.contDiff.comp_contDiffOn (W.closure_jets 0)
  exact hValue.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun q hq => ⟨hq.2,mem_univ _⟩)

theorem physicalFamilyConormalTrace_contDiffOn_closure
    (D : SmoothBoundedDomain (n+1)) (hn : 2<n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (conductivityMetricField A) E) E.source)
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
      -normalMetricPhysicalFluxFactor E (conductivityMetricField A) (Z q))
        ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) :=
    ((normalMetricPhysicalFluxFactor_smooth_positive E hE hEi
      (conductivityMetricField A) hG).1.comp hZ.contDiffOn (fun q hq => hq.2)).neg
  apply (hc.mul hT).congr
  intro q hq
  exact physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide f hSlice hq.2

end WeightedCalderon.GreenSource
