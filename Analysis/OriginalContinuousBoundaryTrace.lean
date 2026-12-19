module

public import GeometricTrace
public import BoundaryTestSeparation
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ContinuousRepresentative

/-! The manuscript's genuine fractional/geometric trace agrees with an
actual continuous representative on the compact closure. No pointwise
boundary restriction is assumed as a trace law. The proof constructs the
inward approximation partition from the true smooth defining-function
geometry and applies the attributed PDEAtlas continuous trace theorem.
Consequently equality of genuine traces gives pointwise boundary equality,
and the genuine original smooth-closure zero-trace condition is equivalent
to pointwise vanishing for such continuous representatives.
Continuity of an arbitrary nonlinear background remains an explicit input.
New bridge: Codex AI. Reuse: PDEAtlas Team,
Apache-2.0, immutable 5667695a5658fd715b2b0066e961f33fe056b258,
ContinuousRepresentative.lean, selectively rechecked with Lean4.35.0;
Mathlib measure/topology and the attributed actual Sobolev bridges. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1 SobolevSpace.Approximation.UpToBoundary
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped InnerProductSpace ContDiff Topology Gradient ENNReal Sobolev

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem geometricTrace_ae_eq_of_continuousOn
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hu : MemW1p D.carrier p u g)
    (hcu : ContinuousOn u (closure (D.carrier : Set (Space (m+1))))) :
    (geometricTrace D hu : Space (m+1) → ℝ) =ᵐ[surfaceMeasure D.carrier] u := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  letI := D.geometricAtlas
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  exact traceLp_eq_ae_of_continuousOn P p hu.toAtlasSobolev hcu hu.toAtlasSobolev_value_ae

 theorem eqOn_boundary_of_geometricTrace_eq_of_continuousOn
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    {us ut : Space (m+1) → ℝ} {gs gt : Space (m+1) → Space (m+1)}
    (hus : MemW1p D.carrier p us gs) (hut : MemW1p D.carrier p ut gt)
    (htrace : geometricTrace D hus = geometricTrace D hut)
    (hcs : ContinuousOn us (closure (D.carrier : Set (Space (m+1)))))
    (hct : ContinuousOn ut (closure (D.carrier : Set (Space (m+1))))) :
    EqOn us ut (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  have hs := geometricTrace_ae_eq_of_continuousOn D hus hcs
  have ht := geometricTrace_ae_eq_of_continuousOn D hut hct
  rw [htrace] at hs
  exact ConductivityMetric.continuous_boundary_eqOn_of_ae_eq
    (hcs.mono frontier_subset_closure) (hct.mono frontier_subset_closure) (hs.symm.trans ht)

 theorem hasZeroTrace_iff_zero_on_boundary_of_continuousOn
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hu : MemW1p D.carrier p u g)
    (hcu : ContinuousOn u (closure (D.carrier : Set (Space (m+1))))) :
    HasZeroTrace D.carrier p u g ↔ ∀ x ∈ frontier (D.carrier : Set (Space (m+1))), u x = 0 := by
  letI := D.geometricAtlas
  have ht := geometricTrace_ae_eq_of_continuousOn D hu hcu
  rw [← geometricTrace_eq_zero_iff D hu]
  constructor
  · intro hz
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz
    have hae : u =ᵐ[surfaceMeasure D.carrier] (fun _ ↦ 0) := ht.symm.trans hzero
    exact ConductivityMetric.continuous_boundary_eqOn_of_ae_eq
      (hcu.mono frontier_subset_closure) continuousOn_const hae
  · intro hz
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [ht,ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
      isClosed_frontier.measurableSet] with x hx hxb
    exact hx.trans (hz x hxb)

end WeightedCalderon.WeakProblem
