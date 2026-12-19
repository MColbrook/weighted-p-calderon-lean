module

public import CappedHalfPowerLimit
public import Mathlib.Topology.Sequences

/-!
# Identification of actual bounded gradients from their capped half-power limit

Finite-dimensional compactness and the genuine radial-power homeomorphism
identify every cluster point. Thus a bounded vector sequence with a true
capped half-power limit converges to the unique original inverse-power
value. The final statement transfers this to actual a.e. vector fields.
No weak-solution limit or continuity of a limiting gradient is assumed.
Author: Codex AI; Mathlib compact cluster/subsequences.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

theorem tendsto_of_cappedHalfPower_tendsto
    (p : ℝ) (hp : 1 < p) (ε L : ℕ → ℝ) (a : ℕ → E) (v : E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (N : ℝ) (hbound : ∀ j, ‖a j‖ ≤ N)
    (hhalf : Tendsto (fun j => cappedHalfPower p (ε j) (L j) (a j)) atTop (𝓝 v)) :
    Tendsto a atTop (𝓝 (radialPowerMap (p / 2)⁻¹ v)) := by
  apply (isCompact_closedBall (0 : E) N).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun j => by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound j)
  intro x hx hcluster
  obtain ⟨φ, hφ, hsub⟩ := hcluster.tendsto_subseq
  have hactual := cappedHalfPower_tendsto p hp (ε ∘ φ) (L ∘ φ) (a ∘ φ) x
    (fun j => hεpos (φ j)) (fun j => hε1 (φ j)) (fun j => hLone (φ j))
    (hε.comp hφ.tendsto_atTop) (hL.comp hφ.tendsto_atTop) hsub
  have heq : v = radialPowerMap (p / 2) x := tendsto_nhds_unique
    (hhalf.comp hφ.tendsto_atTop) hactual
  calc
    x = radialPowerMap (p / 2)⁻¹ (radialPowerMap (p / 2) x) :=
      (radialPowerMap_inverse (p / 2) (by linarith) x).symm
    _ = _ := congrArg (radialPowerMap (p / 2)⁻¹) heq.symm

theorem ae_tendsto_of_cappedHalfPower_tendsto
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (hp : 1 < p) (ε L : ℕ → ℝ) (a : ℕ → α → E) (v : α → E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (N : ℝ) (hbound : ∀ j, ∀ᵐ x ∂μ, ‖a j x‖ ≤ N)
    (hhalf : ∀ᵐ x ∂μ, Tendsto (fun j => cappedHalfPower p (ε j) (L j) (a j x)) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (radialPowerMap (p / 2)⁻¹ (v x))) := by
  filter_upwards [ae_all_iff.mpr hbound, hhalf] with x hx hlim
  exact tendsto_of_cappedHalfPower_tendsto p hp ε L (fun j => a j x) (v x)
    hεpos hε1 hLone hε hL N hx hlim


end WeightedCalderon.CriticalRegularity
