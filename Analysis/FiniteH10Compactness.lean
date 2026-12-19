module

public import PDE.Spaces.Sobolev.Compactness.Rellich.ZeroExtension
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Real.Sqrt

/-!
# Actual common strong L2 subsequence for finitely many H10 components

A true uniform native H10 graph budget yields membership in a genuine
compact image of the bounded-domain Rellich operator. The finite product
is compact and gives one strictly increasing subsequence for every
component simultaneously. Reuses PDEAtlas's proved concrete zero-extension
Rellich map (pinned commit 5667695a5658fd715b2b0066e961f33fe056b258,
Apache-2.0) and Mathlib compact subsequences/Tychonov.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_common_L2_subsequence_of_H10_budget {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hVb : Bornology.IsBounded V)
    {ι : Type*} [Fintype ι] (T : ℕ → ι → Wkp0SpaceOn n 1 2 V)
    (B : ℝ) (hB : 0 ≤ B) (hbudget : ∀ j, (∑ i : ι, ‖T j i‖ ^ 2) ≤ B) :
    ∃ (g : ι → DerivLp n 2 V) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun j => baseCoordCLM (T (φ j) i)) atTop (𝓝 (g i)) := by
  classical
  have hnorm (j : ℕ) (i : ι) : ‖T j i‖ ≤ Real.sqrt B := by
    have hh := (Finset.single_le_sum (fun k _ => sq_nonneg ‖T j k‖) (Finset.mem_univ i)).trans (hbudget j)
    exact Real.le_sqrt_of_sq_le hh
  have hcompact := baseCoordCLM.isCompactOperator_of_bounded (n := n) hV hVb
  obtain ⟨K, hK, himage⟩ := hcompact.image_closedBall_subset_compact
    (f := (baseCoordCLM (n := n) (Ω := V)).toLinearMap) (Real.sqrt B)
  have hmem (j : ℕ) (i : ι) : baseCoordCLM (T j i) ∈ K := by
    apply himage
    exact ⟨T j i, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm j i, rfl⟩
  have hprod : IsCompact (Set.pi univ (fun _ : ι => K)) := isCompact_univ_pi (fun _ => hK)
  have hprodmem (j : ℕ) : (fun i : ι => baseCoordCLM (T j i)) ∈ Set.pi univ (fun _ : ι => K) := by
    intro i _
    exact hmem j i
  obtain ⟨g, _, φ, hφ, hlim⟩ := hprod.tendsto_subseq hprodmem
  refine ⟨g, φ, hφ, ?_⟩
  intro i
  simpa only [Function.comp_apply] using! (continuous_apply i).continuousAt.tendsto.comp hlim


end WeightedCalderon.CriticalRegularity
