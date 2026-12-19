module

public import NativePairedGreenCoordinates
public import NativeGreenDistributionRestriction
public import Proof.CalderonN.ChartGeometry

/-! A genuine nonempty pole ball compactly contained in the known smooth side and separated from the contact. No nonempty-pole-set or exterior-point premise is added. The defining function's actual nonzero derivative proves existence of a negative point. Codex AI; pinned CalderonN smooth-side geometry and Mathlib proper-ball geometry retain their original attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter Metric
open CalderonN WeightedCalderon.GreenSource
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_known_side_compact_pole_ball
    {Ω W : Set Y} (hW : IsOpen W) (hside : ContainsSmoothSide Ω W) :
    ∃ (q : Y) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : Y) ∉ closedBall q r := by
  classical
  obtain ⟨V,s,hV,h0V,hVΩ,hs,hs0,hDs,hneg⟩ := hside
  let N : Set Y := {x ∈ V | s x < 0}
  have hsideN : ContainsSmoothSide Ω N :=
    ⟨V,s,hV,h0V,hVΩ,hs,hs0,hDs,Subset.rfl⟩
  have hNne : N.Nonempty := by
    by_contra hn
    have he : N = ∅ := not_nonempty_iff_eq_empty.mp hn
    simpa only [he,closure_empty,mem_empty_iff_false] using hsideN.mem_closure
  obtain ⟨q,hq⟩ := hNne
  have hqW : q ∈ W := hneg hq
  have hq0 : q ≠ (0 : Y) := by
    intro he
    have hh : s q < 0 := hq.2
    simpa only [he,hs0,lt_self_iff_false] using hh
  have hA : IsOpen (W \ {(0 : Y)}) := hW.sdiff isClosed_singleton
  have hqA : q ∈ W \ {(0 : Y)} :=
    ⟨hqW,fun he => hq0 (mem_singleton_iff.mp he)⟩
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hA q hqA
  have hhalf : closedBall q (R/2) ⊆ W \ {(0 : Y)} := by
    intro x hx
    apply hball
    change dist x q < R
    have hd : dist x q ≤ R/2 := hx
    linarith
  exact ⟨q,R/2,by positivity,isCompact_closedBall _ _,
    fun x hx => (hhalf hx).1,fun hx => (hhalf hx).2 (mem_singleton _)⟩

end WeightedCalderon.DistributionRegularity
end
