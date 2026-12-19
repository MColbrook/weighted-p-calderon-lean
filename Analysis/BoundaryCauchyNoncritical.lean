module

public import BoundaryTangentialDerivative
public import OriginalContinuousWeakFlux
public import OriginalContinuousBoundaryTrace
public import SmoothPhysicalBoundaryCharts

/-! True original nonlinear Cauchy data transfer noncriticality without
assuming a nonzero tangential derivative. If the second gradient vanished,
its normal flux would vanish. Positivity of the first conductivity and the
nonzero first gradient force its normal component to vanish as well, so
that first gradient itself is a genuine tangent direction. Boundary value
agreement and actual within-closure derivatives then force its squared
norm to vanish, a contradiction. Both purely normal and tangential cases
are included. The actual DN/trace specialization constructs the original
chart and derives both Cauchy data, retaining closure continuity and actual
within-closure derivatives as explicit PDE regularity hypotheses.
Author: Codex AI, retaining all pinned attribution. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology Gradient ENNReal

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem actual_boundary_noncritical_of_nonlinear_cauchy_data
    {n : ℕ} [NeZero n] (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (u v : Space n → ℝ) (htrace : EqOn u v (U ∩ frontier Ω))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0)
    (a b : Space n)
    (hu : HasFDerivWithinAt u ((InnerProductSpace.toDual ℝ (Space n)) a) (closure Ω) P)
    (hv : HasFDerivWithinAt v ((InnerProductSpace.toDual ℝ (Space n)) b) (closure Ω) P)
    (p γs γt : ℝ) (hγs : 0 < γs) (ha : a ≠ 0)
    (hflux : ⟪flux p γs a,actualChartOutwardUnitNormal e i P⟫_ℝ =
      ⟪flux p γt b,actualChartOutwardUnitNormal e i P⟫_ℝ) : b ≠ 0 := by
  intro hb
  have hcoef : γs * ‖a‖ ^ (p-2) ≠ 0 :=
    mul_ne_zero hγs.ne' (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _).ne'
  have hf : (γs * ‖a‖ ^ (p-2)) * ⟪a,actualChartOutwardUnitNormal e i P⟫_ℝ = 0 := by
    simpa only [hb,flux,smul_zero,inner_zero_left,real_inner_smul_left] using hflux
  have hnormal : ⟪a,actualChartOutwardUnitNormal e i P⟫_ℝ = 0 :=
    (mul_eq_zero.mp hf).resolve_left hcoef
  have hza : (fderiv ℝ e P a) i = 0 := by
    have heq : ⟪a,actualChartOutwardUnitNormal e i P⟫_ℝ =
        ⟪(0 : Space n),actualChartOutwardUnitNormal e i P⟫_ℝ := by
      simpa only [inner_zero_left] using hnormal
    simpa only [map_zero,PiLp.zero_apply] using
      (actualChartNormalFlux_eq_iff e he hei i P hPe a 0).mp heq
  have ht := @actual_boundary_tangential_gradient_eq n inferInstance Ω U hU e he hei i hside
    u v htrace P hPU hPe hPi a b hu hv a hza
  rw [hb,inner_zero_left] at ht
  exact ha (inner_self_eq_zero.mp ht)

 theorem geometricTrace_nonlinearDN_boundary_noncritical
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
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (hDs : HasFDerivWithinAt us ((InnerProductSpace.toDual ℝ (Space (m+1))) (gs P))
      (closure (D.carrier : Set (Space (m+1)))) P)
    (hDt : HasFDerivWithinAt ut ((InnerProductSpace.toDual ℝ (Space (m+1))) (gt P))
      (closure (D.carrier : Set (Space (m+1)))) P)
    (hns : gs P ≠ 0) : gt P ≠ 0 := by
  letI : NeZero (m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  obtain ⟨e,hPe,he,hei,hside,hPi,_,_⟩ :=
    exists_smooth_flattening_chart_of_source_boundary D.carrier D.smoothBoundary P hP
  have hboundary := eqOn_boundary_of_geometricTrace_eq_of_continuousOn D hus.2.1 hut.2.1
    (htraceS.trans htraceT.symm) hcs hct
  have hvalues : EqOn us ut (Set.univ ∩ frontier (D.carrier : Set (Space (m+1)))) :=
    hboundary.mono inter_subset_right
  have hflux := originalWeakNonlinearNormalFlux_eq_of_nonlinearDN_eq D hn hp hγs hγt hus hut
    hgs hgt F htraceS htraceT hDN hP
  rw [SobolevSpace.Trace.C1.normalFlux_eq_inner _ hP,
    SobolevSpace.Trace.C1.normalFlux_eq_inner _ hP,
    ← actualChartOutwardUnitNormal_eq_intrinsic e he hei (Fin.last m) hside P hPe hP] at hflux
  have hside' : ∀ x ∈ e.source, x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < e x (Fin.last m) := hside
  exact @actual_boundary_noncritical_of_nonlinear_cauchy_data (m+1) inferInstance
    (D.carrier : Set (Space (m+1))) Set.univ isOpen_univ e he hei (Fin.last m) hside'
    us ut hvalues P (mem_univ P) hPe hPi (gs P) (gt P) hDs hDt p (γs P) (γt P)
    (hγs.2 P (frontier_subset_closure hP)) hns hflux

end WeightedCalderon.ConductivityMetric
