module
public import NormalLogParametrixCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Actual uniform Euclidean norm comparability of the genuine normal inverse,
from compact derivative bounds and the mean-value theorem on the two fixed
convex product rooms. The constants are constructed BEFORE both varying points.
No inverse norm bound or metric-distance estimate is supplied.
New assembly: Codex AI; Mathlib Apache-2.0 mean value and
prior attributed normal geometry are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_convex_smooth_lipschitz_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D K : Set E) (hD : IsOpen D) (hK : IsCompact K) (hConvex : Convex ℝ K)
    (hKD : K ⊆ D) (f : E → F) (hf : ContDiffOn ℝ ∞ f D) :
    ∃ C > 0,∀ x ∈ K,∀ y ∈ K,‖f y - f x‖ ≤ C * ‖y-x‖ := by
  have hDf : ContinuousOn (fderiv ℝ f) K :=
    ((hf.fderiv_of_isOpen (m := ∞) hD (by simp)).continuousOn).mono hKD
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ f) hDf
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx y hy
  exact hConvex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf.contDiffAt (hD.mem_nhds (hKD hz))).differentiableAt (by simp))
    (fun z hz => (hM z hz).trans (le_max_left _ _)) hx hy

theorem normalLog_inverse_distance_comparison
    {n : ℕ} [NeZero n] [Nontrivial (Fin n)]
    {Y Ω : Set (X n)} {g : MetricField n}
    (e : Frame n) (he : ∀ i,ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap)
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (q0 : X n) (s t : ℝ) (ht : 0 ≤ t)
    (D : Set (X n × X n)) (hD : IsOpen D)
    (Z : X n × X n → X n) (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D)
    (hCenters : Metric.closedBall q0 s ⊆ Y)
    (hNorm : ∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,‖Z p‖ ≤ t)
    (hForward : ∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
      normalLogChartMap e expMap p.2 (Z p) = p.1)
    (hDiag : ∀ q ∈ Y,Z (q,q) = 0) :
    ∃ A > 0,∃ B > 0,∀ x ∈ Metric.closedBall q0 s,∀ q ∈ Metric.closedBall q0 s,
      ‖Z (x,q)‖ ≤ A * dist x q ∧ dist x q ≤ B * ‖Z (x,q)‖ := by
  let K := Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
  have hK : IsCompact K := (isCompact_closedBall q0 s).prod (isCompact_closedBall q0 s)
  have hKC : Convex ℝ K := (convex_closedBall q0 s).prod (convex_closedBall q0 s)
  obtain ⟨A,hA,hInv⟩ := exists_compact_convex_smooth_lipschitz_bound D K hD hK hKC hRoom Z hZ
  let F : X n × X n → X n := fun p => normalLogChartMap e expMap p.1 p.2
  have hF : ContDiff ℝ ∞ F := contDiff_normalLogChartFamily e he expMap hExp
  let Kf := Metric.closedBall q0 s ×ˢ Metric.closedBall (0 : X n) t
  have hKf : IsCompact Kf := (isCompact_closedBall q0 s).prod (isCompact_closedBall 0 t)
  have hKfC : Convex ℝ Kf := (convex_closedBall q0 s).prod (convex_closedBall 0 t)
  obtain ⟨B,hB,hFor⟩ := exists_compact_convex_smooth_lipschitz_bound
    univ Kf isOpen_univ hKf hKfC (subset_univ _) F hF.contDiffOn
  refine ⟨A,hA,B,hB,?_⟩
  intro x hx q hq
  have hPair : ‖(x,q)-(q,q)‖ = dist x q := by
    change max ‖x-q‖ ‖q-q‖ = dist x q
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),dist_eq_norm]
  have hInvBound := hInv (q,q) ⟨hq,hq⟩ (x,q) ⟨hx,hq⟩
  rw [hDiag q (hCenters hq),sub_zero,hPair] at hInvBound
  have hZero : (0 : X n) ∈ Metric.closedBall (0 : X n) t :=
    Metric.mem_closedBall_self ht
  have hZt : Z (x,q) ∈ Metric.closedBall (0 : X n) t :=
    mem_closedBall_zero_iff.mpr (hNorm (x,q) ⟨hx,hq⟩)
  have hForBound := hFor (q,0) ⟨hq,hZero⟩ (q,Z (x,q)) ⟨hq,hZt⟩
  have hF0 : F (q,0) = q :=
    normalLogChartMap_zero_of_normalCoordinates hN e (hCenters hq)
  have hFZ : F (q,Z (x,q)) = x := hForward (x,q) ⟨hx,hq⟩
  have hPairF : ‖(q,Z (x,q))-(q,0)‖ = ‖Z (x,q)‖ := by
    change max ‖q-q‖ ‖Z (x,q)-0‖ = ‖Z (x,q)‖
    simp only [sub_self,sub_zero,norm_zero,max_eq_right (norm_nonneg _)]
  rw [hF0,hFZ,hPairF] at hForBound
  exact ⟨hInvBound,by simpa only [dist_eq_norm] using hForBound⟩

end WeightedCalderon.DistributionRegularity
