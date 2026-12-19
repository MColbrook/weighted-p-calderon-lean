module
public import NormalNewtonianForwardQuadratic
public import NormalLogJointInverse
public import Proof.CalderonN.MetricConnection
/-! Uniform metric norm error for the actual common normal inverse. Compact
metric comparison, the actual forward Taylor remainder and inverse distance
comparison are derived internally. No Taylor or norm-comparison budget is a
caller certificate. Codex AI; attributed canonical-frame and metric
algebra, Mathlib norm and compact comparison proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]
local notation "E" => X n

theorem normalNewtonian_inverse_metric_norm_error
    (g : MetricField n) (hg : SmoothMetric univ g)
    (K Ω : Set E) (expMap : E×E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hN : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s t : ℝ) (ht : 0≤t)
    (D : Set (E×E)) (Z : E×E → E) (hD : IsOpen D) (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : closedBall q0 s ×ˢ closedBall q0 s ⊆ D)
    (hCenters : closedBall q0 s ⊆ K)
    (hNorm : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,‖Z p‖≤t)
    (hForward : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,
      normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p)=p.1)
    (hDiag : ∀ q∈closedBall q0 s,Z (q,q)=0) :
    ∃ c B : ℝ,0<c ∧ 0≤B ∧
      ∀ x∈closedBall q0 s,∀ q∈closedBall q0 s,
        c*dist x q≤‖Z (x,q)‖ ∧
        c*dist x q≤Real.sqrt (metricPair g q (x-q) (x-q)) ∧
        |‖Z (x,q)‖-Real.sqrt (metricPair g q (x-q) (x-q))|≤B*(dist x q)^2 := by
  let e : Frame n := fun q => smoothMetricFrame (g q)
  have he := normalLogCanonicalFrame_smooth g hg
  have hFrame (q : E) := normalLogCanonicalFrame_orthonormal g hg q
  have hNC := normalCoordinates_mono_centers hN hCenters
  obtain ⟨A,hA,B0,hB0,hDistance⟩ := normalLog_inverse_distance_comparison
    e he expMap hExp hNC q0 s t ht D hD Z hZ hRoom (Subset.refl _)
    hNorm hForward hDiag
  obtain ⟨T,hT,hTaylor⟩ := exists_normalNewtonian_forward_quadratic_remainder
    g hg K Ω expMap hExp R hN q0 s t ht hCenters
  obtain ⟨c0,C0,hc0,hC0,hMetric⟩ := exists_uniform_metric_comparison
    (isCompact_closedBall q0 s)
    (fun i j => (hg.1 i j).continuousOn.mono (subset_univ _))
    (fun q _ => hg.2 q (mem_univ q))
  have hcroot : 0<Real.sqrt c0 := Real.sqrt_pos.2 hc0
  have hNorms (q : E) (hq : q∈closedBall q0 s) (v : E) :
      Real.sqrt c0*‖v‖≤‖frameCoordinates g q (e q) v‖ ∧
      ‖frameCoordinates g q (e q) v‖≤Real.sqrt C0*‖v‖ := by
    have hsq := norm_frameCoordinates_sq g q v (e q) (hFrame q)
    have hcmp := hMetric q hq v
    change c0*‖v‖^2≤metricPair g q v v ∧ metricPair g q v v≤C0*‖v‖^2 at hcmp
    rw [← hsq] at hcmp
    constructor
    · apply (sq_le_sq₀ (mul_nonneg hcroot.le (norm_nonneg _)) (norm_nonneg _)).mp
      simpa only [mul_pow,Real.sq_sqrt hc0.le] using hcmp.1
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      simpa only [mul_pow,Real.sq_sqrt hC0] using hcmp.2
  have hSub (q u v : E) :
      frameCoordinates g q (e q) (u-v)=
        frameCoordinates g q (e q) u-frameCoordinates g q (e q) v := by
    ext i
    change metricPair g q (u-v) (e q i)=metricPair g q u (e q i)-metricPair g q v (e q i)
    simp only [← metricBilinear_apply,map_sub,sub_apply]
  let c : ℝ := min B0⁻¹ (Real.sqrt c0)
  let B : ℝ := Real.sqrt C0*T*A^2
  have hc : 0<c := lt_min (inv_pos.mpr hB0) hcroot
  have hB : 0≤B := by dsimp only [B];positivity
  refine ⟨c,B,hc,hB,fun x hx q hq => ?_⟩
  let v := x-q
  let w := frameVector e q (Z (x,q))
  have hCoordW : frameCoordinates g q (e q) w=Z (x,q) := by
    simpa only [w,frameVector] using
      frameCoordinates_frameVector g q (Z (x,q)) (e q) (hFrame q)
  have hMetricNorm : Real.sqrt (metricPair g q v v)=‖frameCoordinates g q (e q) v‖ := by
    rw [← norm_frameCoordinates_sq g q v (e q) (hFrame q),Real.sqrt_sq (norm_nonneg _)]
  have hVnorm : ‖v‖=dist x q := by rw [dist_eq_norm]
  have hInvLower : c*dist x q≤‖Z (x,q)‖ := by
    calc
      _ ≤ B0⁻¹*dist x q := mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
      _ = dist x q/B0 := by ring
      _ ≤ ‖Z (x,q)‖ := (div_le_iff₀ hB0).mpr (by
        simpa only [mul_comm] using (hDistance x hx q hq).2)
  have hMetricLower : c*dist x q≤Real.sqrt (metricPair g q v v) := by
    rw [hMetricNorm,← hVnorm]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
      (hNorms q hq v).1
  refine ⟨hInvLower,hMetricLower,?_⟩
  have hz : Z (x,q)∈closedBall (0 : E) t := mem_closedBall_zero_iff.mpr (hNorm (x,q) ⟨hx,hq⟩)
  have hErr := hTaylor q hq (Z (x,q)) hz
  rw [hForward (x,q) ⟨hx,hq⟩] at hErr
  have hGap : |‖Z (x,q)‖-‖frameCoordinates g q (e q) v‖|≤Real.sqrt C0*(T*‖Z (x,q)‖^2) := by
    calc
      _ ≤ ‖Z (x,q)-frameCoordinates g q (e q) v‖ := abs_norm_sub_norm_le _ _
      _ = ‖frameCoordinates g q (e q) (w-v)‖ := by rw [hSub q w v,hCoordW]
      _ ≤ Real.sqrt C0*‖w-v‖ := (hNorms q hq (w-v)).2
      _ = Real.sqrt C0*‖x-q-frameVector e q (Z (x,q))‖ := by
        rw [norm_sub_rev]
      _ ≤ _ := mul_le_mul_of_nonneg_left hErr (Real.sqrt_nonneg _)
  rw [hMetricNorm]
  have hPow := pow_le_pow_left₀ (norm_nonneg _) (hDistance x hx q hq).1 2
  exact hGap.trans (by
    calc
      Real.sqrt C0*(T*‖Z (x,q)‖^2) ≤ Real.sqrt C0*(T*(A*dist x q)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hT.le) (Real.sqrt_nonneg _)
      _ = B*(dist x q)^2 := by dsimp only [B];ring)

end WeightedCalderon.DistributionRegularity
end
