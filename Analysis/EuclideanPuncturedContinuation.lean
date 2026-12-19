module

public import Proof.CalderonPatch.PuncturedInterior
public import Proof.CalderonN.ChartUniqueContinuation

import Mathlib.Analysis.Normed.Module.Connected

/-! A genuinely connected Euclidean regular region stays connected after
removing one point in dimension at least two. The actual scalar
Laplace--Beltrami unique continuation theorem then propagates vanishing
from a nonempty open cap through that punctured region.

The topology proof adapts the dense-local-intersection argument in
pinned BSD-3-Clause OpenAICalderon PuncturedInterior. The scalar continuation
theorem is reused with its actual smooth positive metric, not supplied
as a continuation certificate. Author: Codex AI. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Filter Metric Set
open scoped ContDiff Topology

namespace WeightedCalderon.GreenSource

variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem isConnected_open_punctured_euclidean
    (hn : 2 ≤ m+1) {U : Set Y} (hU : IsOpen U) (hConn : IsConnected U)
    (P : Y) : IsConnected (U \ {P}) := by
  have hRank : 1 < Module.rank ℝ Y := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < m+1 from hn)
  let S := U \ {P}
  have hS : IsOpen S := hU.sdiff isClosed_singleton
  have hDense : U ⊆ closure S := by
    intro x hx
    by_cases hxp : x = P
    · subst x
      apply mem_closure_iff_nhds.mpr
      intro V hV
      obtain ⟨r, hr, hB⟩ :=
        Metric.mem_nhds_iff.mp (inter_mem hV (hU.mem_nhds hx))
      obtain ⟨z, hz, hzP⟩ :=
        (CalderonPatch.isConnected_puncturedBall hRank P hr).1
      exact ⟨z, (hB hz).1, (hB hz).2, hzP⟩
    · exact subset_closure ⟨hx, fun h => hxp (mem_singleton_iff.mp h)⟩
  obtain ⟨x, hx⟩ := hConn.1
  refine ⟨closure_nonempty_iff.mp ⟨x, hDense hx⟩,
    CalderonPatch.isPreconnected_of_dense_local_intersections
      hConn.2 sdiff_subset hDense ?_⟩
  intro x hxU
  by_cases hxp : x = P
  · subst x
    obtain ⟨r, hr, hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    refine ⟨ball P r, ball_mem_nhds P hr, ?_⟩
    have hEq : ball P r ∩ S = ball P r \ {P} := by
      ext z
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hBU h.1, h.2⟩⟩
    rw [hEq]
    exact (CalderonPatch.isConnected_puncturedBall hRank P hr).2
  · have hxS : x ∈ S := ⟨hxU, fun h => hxp (mem_singleton_iff.mp h)⟩
    obtain ⟨r, hr, hBS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hxS)
    refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
    rw [inter_eq_left.mpr hBS]
    exact (Metric.isConnected_ball hr).2

theorem metric_harmonic_zero_on_punctured_of_open
    (hn : 2 ≤ m+1) {U V : Set Y}
    (hU : IsOpen U) (hConn : IsConnected U)
    (P : Y) (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U \ {P})
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {w : Y → ℝ} (hw : CalderonN.Harmonic (U \ {P}) g w)
    (hzero : EqOn w 0 V) : EqOn w 0 (U \ {P}) := by
  have hgp : CalderonN.SmoothMetric (U \ {P}) g :=
    ⟨fun i j => (hg.1 i j).mono sdiff_subset, fun x hx => hg.2 x hx.1⟩
  exact CalderonN.harmonic_eq_zero_of_eqOn_open
    (hU.sdiff isClosed_singleton)
    (isConnected_open_punctured_euclidean hn hU hConn P)
    hV hVne hVU hgp hw hzero

end WeightedCalderon.GreenSource
end
