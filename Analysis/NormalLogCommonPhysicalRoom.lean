module
public import NormalLogJointInverse
import Mathlib.Tactic

/-! One common closed physical room for both observation and pole, together
with a genuine smooth framed normal inverse. The radius is constructed from
openness and the actual joint inverse; no uniform inverse hypothesis is added.
New assembly: Codex AI, using pinned OpenAICalderon BSD-3-Clause
normal geometry and Mathlib Apache-2.0 topology. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

theorem exists_closed_product_room_of_zero
    (D : Set (X n × X n)) (hD : IsOpen D)
    (Z : X n × X n → X n) (hZ : ContDiffOn ℝ ∞ Z D)
    (q0 : X n) (hq0 : (q0,q0) ∈ D) (hzero : Z (q0,q0) = 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ s > 0, Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆
      D ∩ Z ⁻¹' Metric.ball (0 : X n) r := by
  have hOpen : IsOpen (D ∩ Z ⁻¹' Metric.ball (0 : X n) r) :=
    hZ.continuousOn.isOpen_inter_preimage hD Metric.isOpen_ball
  have hmem : (q0,q0) ∈ D ∩ Z ⁻¹' Metric.ball (0 : X n) r := by
    refine ⟨hq0,?_⟩
    simpa only [mem_preimage,hzero,Metric.mem_ball,dist_self] using hr
  obtain ⟨eps,heps,hroom⟩ := Metric.isOpen_iff.mp hOpen (q0,q0) hmem
  refine ⟨eps / 2,half_pos heps,?_⟩
  rintro ⟨x,q⟩ ⟨hx,hq⟩
  apply hroom
  change max (dist x q0) (dist q q0) < eps
  exact max_lt_iff.mpr
    ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self heps),
      lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (half_lt_self heps)⟩

theorem exists_normalLog_common_physical_room
    {Y Ω : Set (X n)} (hY : IsOpen Y) (g : MetricField n)
    (hg : SmoothMetric univ g)
    (e : Frame n) (he : ∀ i,ContDiff ℝ ∞ (fun q => e q i))
    (hframe : ∀ q ∈ Y,∀ i j,
      metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    {R : ℝ} (hR : 0 < R) {expMap : X n × X n → X n}
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    (q0 : X n) (hq0 : q0 ∈ Y) (r : ℝ) (hr : 0 < r) :
    ∃ s > 0, ∃ D : Set (X n × X n), IsOpen D ∧
      ∃ Z : X n × X n → X n, ContDiffOn ℝ ∞ Z D ∧
        (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D) ∧
        (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ Ω ×ˢ Y) ∧
        (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
          ‖Z p‖ < r ∧ ‖Z p‖ < R ∧
          normalLogChartMap e expMap p.2 (Z p) = p.1) ∧
        (∀ q ∈ Y,Z (q,q) = 0) ∧
        (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
          Z p = 0 ↔ p.1 = p.2) := by
  let D := normalPairDomain Y g R expMap
  obtain ⟨hD,hDsub,Z,hZ,hRight,hDiag⟩ :=
    exists_normalLog_joint_inverse hY g hg e he hframe hR hN
  obtain ⟨s,hs,hroom⟩ := exists_closed_product_room_of_zero D hD Z hZ q0
    (normalLog_pair_diag_mem hR hN hq0) (hDiag q0 hq0) r hr
  refine ⟨s,hs,D,hD,Z,hZ,fun p hp => (hroom hp).1,
    fun p hp => hDsub (hroom hp).1,?_,hDiag,?_⟩
  · intro p hp
    exact ⟨mem_ball_zero_iff.mp (hroom hp).2,
      (hRight p (hroom hp).1).1,(hRight p (hroom hp).1).2⟩
  · rintro ⟨x,q⟩ hp
    constructor
    · intro hz
      have h := (hRight (x,q) (hroom hp).1).2
      change expMap (q,frameVector e q (Z (x,q))) = x at h
      rw [hz,show frameVector e q 0 = 0 by simp [frameVector],
        hN.exp_zero (hDsub (hroom hp).1).2] at h
      exact h.symm
    · intro hxq
      change x = q at hxq
      subst x
      exact hDiag q (hDsub (hroom hp).1).2

end WeightedCalderon.DistributionRegularity
