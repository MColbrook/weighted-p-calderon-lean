module
public import NewtonianCoefficientResidual
public import NormalLogWitnesses
import Mathlib.Tactic

/-! Constructed compact-pole normal-coordinate Newtonian residual power bounds.
Actual normal coordinates, canonical orthonormal frames, positive tubes and
uniform Taylor cancellation are selected from the smooth SPD metric.
No residual estimate, inverse or point-source certificate is supplied.
This bound alone does not assert a point-source identity or Green asymptotic.
New AI assembly Codex AI; attributed normal geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_normalNewtonian_coefficient_residual_bound
    (hn : 3≤n)
    {Y Ω : Set (X n)} (hΩ : IsOpen Ω) {L : ℝ} {g : MetricField n}
    (hgE : Elliptic Ω L g) (hL : 0<L)
    (hg : ∀ i j,ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i,ContDiff ℝ ∞ (fun q => e q i))
    {expMap : X n×X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (K : Set (X n)) (hK : IsCompact K) (hKY : K⊆Y) (hKΩ : K⊆Ω)
    (hframe : ∀ q∈K,∀ i j,metricPair g q (e q i) (e q j)=if i=j then 1 else 0) :
    ∃ r C : ℝ,0<r ∧ 0≤C ∧
      K ×ˢ Metric.closedBall (0 : X n) r⊆
        {p | 0<(normalLogMetricFamily g e expMap p).det} ∧
      ∀ q∈K,∀ z∈Metric.closedBall (0 : X n) r,z≠0 →
        |newtonianCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g e expMap (q,w) i j-
            (if i=j then 1 else 0)) z|≤C/‖z‖^(n-2) := by
  obtain ⟨r,B,hr,hB,hTube,hBounds⟩ :=
    exists_normalLogCoefficientFamily_uniform_taylor hΩ hgE hL hg e he hExp hN
      K hK hKY hKΩ hframe
  obtain ⟨D,hD,hResidual⟩ := exists_newtonian_coefficient_residual_power_bound hn
  refine ⟨r,D*B,hr,mul_nonneg hD hB,hTube,fun q hq z hz hz0 => ?_⟩
  apply hResidual _ B hB z hz0
  · intro i j
    have hAt : ContDiffAt ℝ ∞
        (fun p => normalLogCoefficientFamily g e expMap p i j) (q,z) :=
      (contDiffOn_normalLogCoefficientFamily g hg e he expMap hExp i j).contDiffAt
        ((isOpen_normalLogMetricFamily_positive g hg e he expMap hExp).mem_nhds
          (hTube ⟨hq,hz⟩))
    have hFixed : ContDiffAt ℝ ∞
        (fun w => normalLogCoefficientFamily g e expMap (q,w) i j) z :=
      hAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact (hFixed.sub contDiffAt_const).differentiableAt (by simp)
  · intro i j
    exact (hBounds q hq z hz i j).1
  · intro i j
    rw [normalLogCoefficientFamily_partial_sub_identity g hg e he expMap hExp q z
      (hTube ⟨hq,hz⟩) i i j]
    simpa only [norm_axis,mul_one] using (hBounds q hq z hz i j).2 (axis i)

theorem exists_normalNewtonian_constructed_residual
    (hn : 3≤n) (g : MetricField n) (hg : SmoothMetric univ g)
    (Y Ω : Set (X n)) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y⊆Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : X n×X n → X n) (r C : ℝ),
      0<R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧ 0<r ∧ 0≤C ∧
      Y ×ˢ Metric.closedBall (0 : X n) r⊆
        {p | 0<(normalLogMetricFamily g (fun q => smoothMetricFrame (g q)) expMap p).det} ∧
      ∀ q∈Y,∀ z∈Metric.closedBall (0 : X n) r,z≠0 →
        |newtonianCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g (fun q => smoothMetricFrame (g q))
            expMap (q,w) i j-(if i=j then 1 else 0)) z|≤C/‖z‖^(n-2) := by
  obtain ⟨L,hL,hEll⟩ := exists_normalLog_elliptic_on_compact g hg (closure Ω) hcΩ
  have hEllΩ : Elliptic Ω L g :=
    ⟨fun i j => (hEll.1 i j).mono subset_closure,
      fun q hq => hEll.2 q (subset_closure hq)⟩
  obtain ⟨R,expMap,hR,hExp,hN⟩ := exists_normalLog_coordinates g hg Y Ω hY hΩ hYΩ
  have hgEntries (i j : I n) : ContDiff ℝ ∞ (fun q => g q i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  obtain ⟨r,C,hr,hC,hTube,hRes⟩ := exists_normalNewtonian_coefficient_residual_bound hn
    hΩ hEllΩ hL hgEntries (fun q => smoothMetricFrame (g q))
    (normalLogCanonicalFrame_smooth g hg) hExp hN Y hY (Subset.refl Y) hYΩ
    (fun q _ => normalLogCanonicalFrame_orthonormal g hg q)
  exact ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,hTube,hRes⟩

end WeightedCalderon.DistributionRegularity
