module
public import FullPaperWeakDNSourceBridge
public import OriginalNoncriticalBoundarySmoothScalar
public import ActualContinuousClosedDomainAEReadout
public import UniformTestForcing
/-! The original weak state supplies actual smoothness of its continuous
gradient on every genuine regular open subset. The closed-domain reading
comes from interior AE equality and actual C1 continuity, not Lp boundary values. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem original_gradient_smooth_on_regular_open {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1 < p)
    (gamma : Space (m+1) → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hu : IsWeakSolution D.carrier p gamma u a)
    (ht : SameTrace D.carrier p u f0 a (gradient f0))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (hVR : V ⊆ (D.carrier : Set (Space (m+1))) ∩ {x | a x≠0}) :
    ContDiffOn ℝ ∞ a V := by
  let Ds := toSourceDomain D
  have huS := (weakSolution_iff_source D.carrier p gamma u a).mp hu
  obtain ⟨w,beta,C,hb,hb1,hw,hwc,hHolder,hValue,hAE,hGradAE,hWeak,hTrace,hRelative,hExt⟩ :=
    exists_original_noncritical_boundary_smooth_scalar_representative
      Ds hn p hp gamma hgamma f0 hf0 u a huS ht
  have hEq := actual_closed_gradient_representative_eq_of_interior_ae
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen w hw a ha hGradAE
  have hGW : ∀ x∈V,gradient w x≠0 := by
    intro x hx
    rw [hEq (subset_closure (hVR hx).1)]
    exact (hVR hx).2
  have hwV : ContDiffOn ℝ ∞ w V :=
    hRelative.mono (fun x hx => ⟨subset_closure (hVR hx).1,hGW x hx⟩)
  have hg := NonlinearRegularity.gradient_contDiffOn_infty V hV w hwV
  exact hg.congr (fun x hx => (hEq (subset_closure (hVR hx).1)).symm)

end PalomarPaper
end
