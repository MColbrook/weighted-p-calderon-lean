module
public import CompactC1JetLimits
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! A common positive Holder exponent and common actual constant give genuine
equicontinuity of the WHOLE family. The uniform radius is constructed from
continuity of the real power modulus at zero; it is not a supplied modulus
certificate. Codex AI; Mathlib metric filters,
real-power continuity and Holder estimates reused/attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem actual_equicontinuous_of_uniform_holder
    {I X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : I → X → Y) (C a : ℝ≥0) (ha : 0 < a)
    (hHolder : ∀ i,HolderWith C a (f i)) : Equicontinuous f := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hCont : ContinuousAt (fun t : ℝ => (C : ℝ)*t^(a : ℝ)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr haR.le))
  have hZero : (C : ℝ)*(0 : ℝ)^(a : ℝ) = 0 := by
    rw [Real.zero_rpow haR.ne',mul_zero]
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hControl⟩ := Metric.continuousAt_iff.mp hCont ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy i
  have hd : dist (dist y x) (0 : ℝ) < δ := by
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg] using hy
  have hp := hControl hd
  have hn : 0 ≤ (C : ℝ)*dist y x^(a : ℝ) :=
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg dist_nonneg _)
  have hPow : (C : ℝ)*dist y x^(a : ℝ) < ε := by
    simpa only [hZero,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hn] using hp
  exact ((hHolder i).dist_le x y).trans_lt (by simpa only [dist_comm] using hPow)

end WeightedCalderon.CriticalRegularity
