module
public import PhysicalNormalMetricFluxFactorSmooth
public import PhysicalNormalTraceJointJets

/-! The actual physical DN conormal readout of a real parameter family equals
the exact normal-metric factor times its genuine normal-curve trace. The
intrinsic physical normal is derived from the true side; no flux certificate
is supplied. Codex AI; accepted actual matrix/metric
flux identification, genuine chart normal and ordinary chain rules reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def physicalFamilyConormalTrace (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (f : P × X (n+1) → ℝ) (q : P × X n) : ℝ :=
  letI := D.geometricAtlas
  SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
    (classicalSmoothMatrixFlux A (fun x => f (q.1,x)))
    (E (signedLayerCoordinates (q.2,0)))

theorem coordDeriv_signed_normal_eq_curve_trace
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E)
    (u : X (n+1) → ℝ) (hu : ContDiff ℝ ∞ u) (y : X n) :
    coordDeriv 0 (u ∘ E) (signedLayerCoordinates (y,0))=
      deriv (fun t : ℝ => u (E (signedLayerCoordinates (y,t)))) 0 := by
  have hγ0 : HasDerivAt (fun t : ℝ => signedLayerCoordinates (y,t))
      (axis (0:Fin (n+1))) 0 := by
    have H : HasDerivAt (fun t : ℝ => signedLayerCoordinates (y,t))
        (signedLayerCoordinates ((0:X n),(1:ℝ))) 0 :=
      signedLayerCoordinates.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0:ℝ) y).prodMk (hasDerivAt_id (0:ℝ)))
    rw [signedLayerCoordinates_axis_normal] at H
    exact H
  have h := ((hu.comp hE).differentiable (by simp) (signedLayerCoordinates (y,0))).hasFDerivAt.comp_hasDerivAt 0 hγ0
  exact h.deriv.symm

theorem physicalFamilyConormalTrace_eq_factor_normal
    (D : SmoothBoundedDomain (n+1)) (hn : 2 < n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock (0:Fin (n+1))
      (pullbackMetric (conductivityMetricField A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (f : P × X (n+1) → ℝ) (hSlice : ∀ p,ContDiff ℝ ∞ (fun x => f (p,x)))
    {q : P × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    physicalFamilyConormalTrace D A E f q=
      -normalMetricPhysicalFluxFactor E (conductivityMetricField A)
        (signedLayerCoordinates (q.2,0))*physicalFamilyNormalTrace E f q := by
  have hSideInv : ∀ x∈E.symm.source,
      x∈(D.carrier : Set (X (n+1))) ↔ 0<E.symm x 0 := by
    intro x hx
    simpa only [E.right_inv hx] using hSide (E.symm x) (E.map_target hx)
  have hFront := inverse_chart_face_mem_frontier
    (D.carrier : Set (X (n+1))) E.symm 0 hSideInv
      (signedLayerCoordinates (q.2,0)) ⟨hq,signedLayerCoordinates_height (q.2,0)⟩
  have H := actual_matrix_normal_chart_flux D hn A hA E hE hEi hG hN hSide
    (fun x => f (q.1,x)) (hSlice q.1) (E (signedLayerCoordinates (q.2,0)))
    (E.map_source hq) hFront
  rw [E.left_inv hq,coordDeriv_signed_normal_eq_curve_trace E hE _ (hSlice q.1)] at H
  exact H

end WeightedCalderon.GreenSource
