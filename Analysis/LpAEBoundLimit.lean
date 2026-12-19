module
public import Mathlib.MeasureTheory.Function.LpOrder

/-! True AE scalar bounds pass through strong Lp convergence.
A genuine subsequence converges AE, constructed by the pinned convergence
in measure theorem. Only a COUNTABLE intersection of bound sets is used.
The scalar bounds may vary and tend to their true limiting constant.
No pointwise convergence, finite measure or uniform AE representative is
assumed. Reuse: Mathlib actual Lp/in-measure subsequence and real limit
order theorems. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

 theorem lp_ae_abs_le_of_tendsto_varying_bounds {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ENNReal} [Fact (1 ≤ p)]
    {u : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ} (hlim : Tendsto u atTop (𝓝 v))
    {C : ℕ → ℝ} {D : ℝ} (hC : Tendsto C atTop (𝓝 D))
    (hbound : ∀ i,∀ᵐ x ∂μ,|u i x| ≤ C i) :
    ∀ᵐ x ∂μ,|v x| ≤ D := by
  obtain ⟨φ,hφ,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr hbound,hpoint] with x hx hpx
  exact le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp hpx)
    (hC.comp hφ.tendsto_atTop) (Eventually.of_forall fun i => Set.mem_iInter.mp hx (φ i))

end WeightedCalderon.Extension
