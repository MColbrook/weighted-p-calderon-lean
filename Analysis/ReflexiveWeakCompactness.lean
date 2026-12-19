module

public import WeakLpCompactness

/-!
# Actual weak ultrafilter compactness in a proved reflexive space

This generalises the checked WeakLpCompactness extraction to the actual
zero-trace Sobolev graph. The compactness input is the kernel-checked
EllipticPDE reflexive closed-ball theorem, not an added analytic axiom.
The compact-filter/evaluation argument follows the attributed companion
module authored by the other weak-foundation agent.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.ReflexiveWeak

open EllipticPdes Filter Set Metric
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_ultrafilter_tendsto_weak (hX : Analysis.IsReflexive X)
    {ι : Type*} {l : Filter ι} [NeBot l] (u : ι → X) (r : ℝ)
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ r) :
    ∃ v : X, ‖v‖ ≤ r ∧ ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧
      Tendsto (fun i => toWeakSpace ℝ X (u i)) (U : Filter ι) (𝓝 (toWeakSpace ℝ X v)) := by
  have hcompact := isCompact_toWeakSpace_closedBall hX r
  have hmem : ∀ᶠ i in l, toWeakSpace ℝ X (u i) ∈ toWeakSpace ℝ X '' closedBall (0 : X) r := by
    filter_upwards [hu] with i hi
    exact ⟨u i, by simpa only [Metric.mem_closedBall, dist_zero_right] using hi, rfl⟩
  have ht : Tendsto (fun i => toWeakSpace ℝ X (u i)) l
      (𝓟 (toWeakSpace ℝ X '' closedBall (0 : X) r)) := tendsto_principal.mpr hmem
  obtain ⟨_, ⟨v, hv, rfl⟩, hcluster⟩ := hcompact.exists_mapClusterPt ht
  obtain ⟨U, hU, htU⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  exact ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv, U, hU, htU⟩

theorem tendsto_evaluation {ι : Type*} {l : Filter ι} {u : ι → X} {v : X}
    (hu : Tendsto (fun i => toWeakSpace ℝ X (u i)) l (𝓝 (toWeakSpace ℝ X v)))
    (ell : StrongDual ℝ X) : Tendsto (fun i => ell (u i)) l (𝓝 (ell v)) := by
  change Tendsto (((WeakBilin.eval (topDualPairing ℝ X).flip ell) : WeakSpace ℝ X → ℝ) ∘
    fun i => toWeakSpace ℝ X (u i)) l
      (𝓝 (WeakBilin.eval (topDualPairing ℝ X).flip ell (toWeakSpace ℝ X v)))
  exact (WeakBilin.eval (topDualPairing ℝ X).flip ell).continuous.continuousAt.tendsto.comp hu

end WeightedCalderon.ReflexiveWeak

end
