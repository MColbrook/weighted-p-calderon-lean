module
public import NormalLogUniformResidual
public import Proof.CalderonN.NormalCoordinates
import Mathlib.Tactic

/-! Construction of normal-coordinate and orthonormal-frame witnesses used by
the planar parametrix. These use genuine smooth positive metrics and compact
sets; no normal chart, ellipticity budget or residual bound is supplied.
OpenAICalderon BSD-3-Clause geometry and Mathlib Apache-2.0 compactness are
reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_normalLog_elliptic_on_compact
    (g : MetricField n) (hg : SmoothMetric univ g)
    (K : Set (X n)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ Elliptic K L g := by
  obtain ⟨c,C,hc,hC,hBounds⟩ := exists_uniform_metric_comparison hK
    (fun i j => (hg.1 i j).continuousOn.mono (subset_univ K))
    (fun q _ => hg.2 q (mem_univ q))
  let L : ℝ := 1 + c⁻¹ + C
  have hL : 0 < L := by dsimp only [L]; positivity
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcL : c⁻¹ ≤ L := by dsimp only [L]; linarith
  have hInv : L⁻¹ ≤ c := by
    have h := inv_le_inv₀ hL (inv_pos.mpr hc) |>.mpr hcL
    simpa only [inv_inv] using h
  have hCL : C ≤ L := by dsimp only [L]; linarith
  refine ⟨L,hL,⟨fun i j => (hg.1 i j).mono (subset_univ K),?_⟩⟩
  intro q hq
  refine ⟨(hg.2 q (mem_univ q)).isHermitian.isSymm.eq,?_⟩
  intro v
  obtain ⟨hLo,hHi⟩ := hBounds q hq v
  change c * ‖v‖ ^ 2 ≤ metricPair g q v v at hLo
  change metricPair g q v v ≤ C * ‖v‖ ^ 2 at hHi
  exact ⟨(mul_le_mul_of_nonneg_right hInv (sq_nonneg ‖v‖)).trans hLo,
    hHi.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg ‖v‖))⟩

theorem exists_normalLog_coordinates
    (g : MetricField n) (hg : SmoothMetric univ g)
    (Y Ω : Set (X n)) (hY : IsCompact Y) (hΩ : IsOpen Ω) (hYΩ : Y ⊆ Ω) :
    ∃ (R : ℝ) (expMap : X n × X n → X n), 0 < R ∧
      ContDiff ℝ ∞ expMap ∧ NormalCoordinates Y Ω g expMap (fun _ => R) := by
  have hEntries (i j : I n) :
      ContDiff ℝ ∞ (fun p : ℝ × X n => g p.2 i j) :=
    (contDiffOn_univ.mp (hg.1 i j)).comp contDiff_snd
  obtain ⟨R,expMap,hR,hExp,hN⟩ := exists_uniform_normalCoordinates
    (γ := fun _ : ℝ => g) hEntries
    (fun _ q => hg.2 q (mem_univ q)) hY hΩ hYΩ
    (S := ({0} : Set ℝ)) isCompact_singleton
  refine ⟨R,expMap 0,hR,?_,hN 0 (mem_singleton 0)⟩
  exact hExp.comp (contDiff_const.prodMk contDiff_id)

end WeightedCalderon.DistributionRegularity
