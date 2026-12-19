module
public import NormalLogWitnesses
import Mathlib.Tactic

/-! A constructed compact-pole planar logarithmic parametrix residual.
The normal map, canonical frame, coefficient ellipticity budget and residual
constant are all chosen from actual global metric smoothness/positivity and
compact geometry. This does not yet assert a point-source law or a Green value
estimate. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_planar_normalLog_constructed_residual
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (Y Ω : Set (X 2)) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y ⊆ Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : X 2 × X 2 → X 2) (r C : ℝ),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧
      0 < r ∧ 0 ≤ C ∧
      Y ×ˢ Metric.closedBall (0 : X 2) r ⊆
        {p | 0 < (normalLogMetricFamily g (fun q => smoothMetricFrame (g q)) expMap p).det} ∧
      ∀ q ∈ Y, ∀ z ∈ Metric.closedBall (0 : X 2) r, ∀ eps : ℝ, eps ≠ 0 →
        |planarRegularizedCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g (fun q => smoothMetricFrame (g q))
            expMap (q,w) i j - (if i = j then 1 else 0)) eps z| ≤ C := by
  obtain ⟨L,hL,hEll⟩ := exists_normalLog_elliptic_on_compact g hg (closure Ω) hcΩ
  have hEllΩ : Elliptic Ω L g :=
    ⟨fun i j => (hEll.1 i j).mono subset_closure,
      fun q hq => hEll.2 q (subset_closure hq)⟩
  obtain ⟨R,expMap,hR,hExp,hN⟩ := exists_normalLog_coordinates g hg Y Ω hY hΩ hYΩ
  have hgEntries (i j : I 2) : ContDiff ℝ ∞ (fun q => g q i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  obtain ⟨r,C,hr,hC,hTube,hRes⟩ := exists_planar_normalLog_regularized_residual_bound
    hΩ hEllΩ hL hgEntries (fun q => smoothMetricFrame (g q))
    (normalLogCanonicalFrame_smooth g hg) hExp hN Y hY (Subset.refl Y) hYΩ
    (fun q _ => normalLogCanonicalFrame_orthonormal g hg q)
  exact ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,hTube,hRes⟩

end WeightedCalderon.DistributionRegularity
