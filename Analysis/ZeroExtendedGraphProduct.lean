module

public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero
public import Mathlib.Tactic

/-!
# Actual representative of a zero-extended compact cutoff product graph

The true native H10 extension to a larger open set has indicator coordinate
rows. A cutoff supported in the smaller open set removes that indicator
pointwise. The product identity therefore holds on the entire larger
restricted measure, and the graph norm is exactly preserved.
Author: Codex AI; reuse PDEAtlas actual zero extension.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem zeroExtended_H10_product_rep {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (η a : EuclideanSpace ℝ (Fin n) → ℝ) (hη : tsupport η ⊆ V)
    (T : Wkp0SpaceOn n 1 2 V)
    (hbase : (baseCoordCLM T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => η x * a x) :
    (baseCoordCLM (ZeroTrace.zeroExtendH10ToSuperset hV hΩ hVΩ T) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => η x * a x := by
  have hz := ZeroTrace.zeroExtendH10ToSuperset_coordinate_apply_ae hV hΩ hVΩ T (baseIndex n 1)
  have hbaseΩ : ∀ᵐ x ∂domainMeasure n Ω, x ∈ V → baseCoordCLM T x = η x * a x := by
    apply (ae_restrict_iff' hV.measurableSet).1
    have hμ : (domainMeasure n Ω).restrict V = domainMeasure n V := by
      rw [domainMeasure, Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hVΩ]
    rw [hμ]
    exact hbase
  filter_upwards [hz, hbaseΩ] with x hzx hbx
  change baseCoordCLM (ZeroTrace.zeroExtendH10ToSuperset hV hΩ hVΩ T) x = V.indicator (fun x => baseCoordCLM T x) x at hzx
  rw [hzx]
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, hbx hx]
  · have hηx : η x = 0 := by
      by_contra hne
      exact hx (hη ((subset_tsupport η) hne))
    rw [indicator_of_notMem hx, hηx, zero_mul]


end WeightedCalderon.CriticalRegularity
