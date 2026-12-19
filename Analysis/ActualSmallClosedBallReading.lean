module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
/-! A genuine within-set equality germ gives pointwise equality on an
actual smaller CLOSED ball intersected with the same set. The radius is
constructed; no boundary or derivative certificate is assumed.
Codex AI; attributed Mathlib neighborhood/metric definitions. -/
@[expose] public section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology
set_option autoImplicit false

theorem exists_actual_small_closed_ball_reading_of_within_germ
    {E F : Type*} [PseudoMetricSpace E]
    (S : Set E) (P : E) (R : ℝ) (hR : 0 < R)
    (f g : E → F) (hEq : f =ᶠ[𝓝[S] P] g) :
    ∃ ρ : ℝ,0 < ρ ∧ ρ ≤ R/64 ∧ EqOn f g (closedBall P ρ∩S) := by
  obtain ⟨V,hV,hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEq
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hV
  let ρ := min (R/64) (ε/2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ ≤ R/64 := min_le_left _ _
  have hρε : ρ ≤ ε/2 := min_le_right _ _
  refine ⟨ρ,hρ,hρR,?_⟩
  intro x hx
  apply hVS
  refine ⟨?_,hx.2⟩
  apply hBall
  have hd : dist x P ≤ ρ := hx.1
  change dist x P < ε
  linarith only [hd,hρε,hε]

end WeightedCalderon.CriticalRegularity
