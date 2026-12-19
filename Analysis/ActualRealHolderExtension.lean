module
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
/-! Real Holder extension by the actual McShane extension on the snowflake metric.
The constant and exponent are preserved. No ambient extension is assumed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem exists_actual_real_holder_extension
    {X : Type*} [PseudoMetricSpace X] (S : Set X) (f : X → ℝ)
    (C γ : ℝ≥0) (hγ0 : 0 < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (hf : HolderOnWith C γ f S) :
    ∃ g : X → ℝ, HolderWith C γ g ∧ Continuous g ∧ EqOn g f S := by
  let Y := Metric.Snowflaking X (γ : ℝ) hγ0 hγ1
  let f0 : Y → ℝ := fun x => f x.val
  let S0 : Set Y := {x | x.val ∈ S}
  have hLip : LipschitzOnWith C f0 S0 := by
    intro x hx y hy
    change edist (f x.val) (f y.val) ≤
      (C : ℝ≥0∞) * edist x.val y.val ^ (γ : ℝ)
    exact hf x.val hx y.val hy
  obtain ⟨g0, hg0, hEq⟩ := hLip.extend_real
  let g : X → ℝ := fun x =>
    g0 (Metric.Snowflaking.toSnowflaking x : Y)
  have hg : HolderWith C γ g := by
    intro x y
    exact hg0 (Metric.Snowflaking.toSnowflaking x : Y)
      (Metric.Snowflaking.toSnowflaking y : Y)
  refine ⟨g, hg, hg.continuous hγ0, ?_⟩
  intro x hx
  exact (hEq (x := (Metric.Snowflaking.toSnowflaking x : Y)) hx).symm

end WeightedCalderon.CriticalRegularity
