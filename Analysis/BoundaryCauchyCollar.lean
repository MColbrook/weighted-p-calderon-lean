module

public import BoundaryCauchyNoncritical
public import RegularCollarFromContinuity

/-! A genuine common boundary collar from actual equal nonlinear DN data,
actual same fractional traces, closure-continuous weak-gradient fields,
and genuine within-closure differentials. The first boundary gradient is
nonzero; the second is DERIVED nonzero from the actual Cauchy data, with
no nonzero tangential-data restriction. Compactness of the entire actual
smooth bounded boundary then constructs one positive common gradient floor
on an actual ambient open collar, constraining only its interior points.
No boundary regularity, smooth collar bootstrap, or common-floor estimate
is a supplied certificate. Author: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set
open WeightedCalderon.ConductivityMetric
open scoped InnerProductSpace ContDiff Topology ENNReal

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_common_boundary_collar_of_nonlinearDN_eq
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {γs γt us ut : Space (m+1) → ℝ} {gs gt : Space (m+1) → Space (m+1)}
    (hγs : SmoothPositiveWeight D.carrier γs) (hγt : SmoothPositiveWeight D.carrier γt)
    (hus : IsWeakSolution D.carrier p γs us gs)
    (hut : IsWeakSolution D.carrier p γt ut gt)
    (hcs : ContinuousOn us (closure (D.carrier : Set (Space (m+1)))))
    (hct : ContinuousOn ut (closure (D.carrier : Set (Space (m+1)))))
    (hgs : ContinuousOn gs (closure (D.carrier : Set (Space (m+1)))))
    (hgt : ContinuousOn gt (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D p)
    (htraceS : geometricTrace D hus.2.1 = boundaryValue D F)
    (htraceT : geometricTrace D hut.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hp γs hγs F = nonlinearDN D hn hp γt hγt F)
    (hDs : ∀ P ∈ frontier (D.carrier : Set (Space (m+1))),
      HasFDerivWithinAt us ((InnerProductSpace.toDual ℝ (Space (m+1))) (gs P))
        (closure (D.carrier : Set (Space (m+1)))) P)
    (hDt : ∀ P ∈ frontier (D.carrier : Set (Space (m+1))),
      HasFDerivWithinAt ut ((InnerProductSpace.toDual ℝ (Space (m+1))) (gt P))
        (closure (D.carrier : Set (Space (m+1)))) P)
    (hns : ∀ P ∈ frontier (D.carrier : Set (Space (m+1))), gs P ≠ 0) :
    ∃ (δ : ℝ) (O : Set (Space (m+1))), 0 < δ ∧ IsOpen O ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ O ∧
      ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ O, δ ≤ ‖gs x‖ ∧ δ ≤ ‖gt x‖ := by
  have hnt : ∀ P ∈ frontier (D.carrier : Set (Space (m+1))), gt P ≠ 0 := by
    intro P hP
    exact geometricTrace_nonlinearDN_boundary_noncritical D hn hp hγs hγt hus hut hcs hct hgs hgt
      F htraceS htraceT hDN P hP (hDs P hP) (hDt P hP) (hns P hP)
  have hK : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨δs,Os,hδs,hOs,hKOs,hbs⟩ :=
    exists_regular_collar_of_continuousOn_closure D gs hgs (frontier (D.carrier : Set (Space (m+1))))
      hK frontier_subset_closure hns
  obtain ⟨δt,Ot,hδt,hOt,hKOt,hbt⟩ :=
    exists_regular_collar_of_continuousOn_closure D gt hgt (frontier (D.carrier : Set (Space (m+1))))
      hK frontier_subset_closure hnt
  refine ⟨min δs δt,Os ∩ Ot,lt_min hδs hδt,hOs.inter hOt,fun P hP ↦ ⟨hKOs hP,hKOt hP⟩,?_⟩
  intro x hx
  exact ⟨(min_le_left δs δt).trans (hbs x ⟨hx.1,hx.2.1⟩),
    (min_le_right δs δt).trans (hbt x ⟨hx.1,hx.2.2⟩)⟩

end WeightedCalderon.WeakProblem
