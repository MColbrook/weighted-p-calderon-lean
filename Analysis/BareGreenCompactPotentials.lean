module

public import BareGreenSourceSmooth
public import MetricKernelSourceSmooth

/-! The exact fixed-support ordinary and metric-volume potentials used
by the local second-jet/range lemmas are smooth from a bare GreenGerm.
All former potential-smoothness premises are discharged. The actual
density-multiplied SAME-support source is constructed by the proved
zero-germ product. Dimension two is retained.
Codex AI; root-authored fixed-support interfaces
and pinned OpenAICalderon/Mathlib proofs are reused with attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
    (hn : 2 ≤ m+1) {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y,ℝ)) :
    ContDiffOn ℝ ∞ (compactKernelPotential K G f) U := by
  have hp := contDiffOn_bareGreenGerm_source_potential hn hU hg hG
    (f : Y → ℝ) f.contDiff f.hasCompactSupport (f.tsupport_subset.trans hKU)
  exact hp.congr (fun x _ => compact_kernel_potential_eq_integral K G f x)

theorem metric_compact_kernel_potential_smooth_of_bareGreenGerm
    (hn : 2 ≤ m+1) {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y,ℝ)) :
    ContDiffOn ℝ ∞
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U :=
  metric_compact_kernel_potential_smooth_of_unweighted hU hg hG K hKU
    (ordinary_compact_kernel_potential_smooth_of_bareGreenGerm hn hU hg hG K hKU) f

end WeightedCalderon.GreenSource
end
