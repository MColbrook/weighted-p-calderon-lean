module

public import BoundaryHeightProjection
public import CappedOriginalWeightBoundarySize
public import ShiftedChartWeakFlux

/-!
# Common-AE physical boundary size implies the actual flat height bound

A true inverse flattening chart transports the ONE physical almost-everywhere
set carrying EVERY nearby boundary center.  Its actual face projection is
then substituted inside that same set.  The resulting estimate is against
the true inward coordinate height on a whole flat neighborhood; no gradient
continuity, pointwise representative or independently exceptional center
family is used.  Author: Codex AI.  Reuse: pinned
Mathlib quasi-measure-preserving chart transport and the proved actual
source boundary-size construction.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

 theorem actual_common_center_size_implies_chart_height_bound {n : ℕ} [NeZero n]
    (Ω : Set (Space n)) (hΩ : MeasurableSet Ω)
    (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n)
    (P : Space n) (hP : P ∈ e.source) (he : ContDiff ℝ ∞ e)
    (hei : ContDiff ℝ ∞ e.symm)
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i) (hface : e P i=0)
    (r C : ℝ) (hr : 0 < r) (hC : 0 ≤ C) :
    ∃ δ K : ℝ,0 < δ ∧ 0 < K ∧ ∀ u f : Space n → ℝ,
      (∀ᵐ x ∂volume.restrict Ω,∀ Q ∈ frontier Ω ∩ ball P r,
        dist x Q < r → |u x-f x|≤C*dist x Q) →
      ∀ᵐ y ∂volume.restrict {y : Space n | 0 < y i},y ∈ ball (e P) δ →
        |u (e.symm y)-f (e.symm y)|≤(C*K)*y i := by
  obtain ⟨δ,K,hδ,hK,hgeometry⟩ :=
    exists_actual_inverse_chart_boundary_projection_bound Ω e i P hP hei hside hface r hr
  refine ⟨δ,K,hδ,hK,?_⟩
  intro u f hbound
  have hfull : ∀ᵐ x ∂volume,x ∈ Ω → ∀ Q ∈ frontier Ω ∩ ball P r,
      dist x Q < r → |u x-f x|≤C*dist x Q := (ae_restrict_iff' hΩ).mp hbound
  have hlocal : ∀ᵐ y ∂volume.restrict e.target,e.symm y ∈ Ω →
      ∀ Q ∈ frontier Ω ∩ ball P r,dist (e.symm y) Q < r →
        |u (e.symm y)-f (e.symm y)|≤C*dist (e.symm y) Q := by
    exact (quasiMeasurePreserving_partialHomeomorph (E := e.symm)
      (hei.of_le (by simp)) (he.of_le (by simp))).tendsto_ae.eventually
        (ae_restrict_of_ae hfull)
  have hlocalImp := (ae_restrict_iff' e.open_target.measurableSet).mp hlocal
  have hposmeas : MeasurableSet {y : Space n | 0 < y i} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).measurableSet
  filter_upwards [ae_restrict_of_ae hlocalImp,ae_restrict_mem (μ := volume) hposmeas]
    with y hy hpos hyδ
  obtain ⟨hyt,hπt,hQ,hx,hnear,hquant⟩ := hgeometry y hyδ
  have hxΩ : e.symm y ∈ Ω :=
    ConductivityMetric.inverse_chart_positive_mapsTo Ω e i hside ⟨hyt,hpos⟩
  have hsize := hy hyt hxΩ (e.symm (boundaryHeightProjection i y)) hQ hnear
  calc
    |u (e.symm y)-f (e.symm y)|≤
        C*dist (e.symm y) (e.symm (boundaryHeightProjection i y)) := hsize
    _≤C*(K*|y i|) := mul_le_mul_of_nonneg_left hquant hC
    _=(C*K)*y i := by rw [abs_of_pos hpos];ring

end WeightedCalderon.CriticalRegularity
