module
public import NormalLogDistanceComparison
public import Mathlib.Analysis.Calculus.MeanValue
/-! A genuine uniform quadratic first-order remainder on a compact convex
smooth room. The derivative Lipschitz budget is constructed from actual compact
smoothness. No Taylor bound is supplied. Codex AI; Mathlib Apache-2.0
mean-value calculus and the attributed compact derivative bound are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_convex_smooth_quadratic_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D K : Set E) (hD : IsOpen D) (hK : IsCompact K) (hConvex : Convex ℝ K)
    (hKD : K ⊆ D) (f : E → F) (hf : ContDiffOn ℝ ∞ f D) :
    ∃ C > 0,∀ x ∈ K,∀ y ∈ K,
      ‖f y-f x-(fderiv ℝ f x) (y-x)‖ ≤ C*‖y-x‖^2 := by
  obtain ⟨C,hC,hLip⟩ := exists_compact_convex_smooth_lipschitz_bound
    D K hD hK hConvex hKD (fderiv ℝ f) (hf.fderiv_of_isOpen (m := ∞) hD (by simp))
  refine ⟨C,hC,fun x hx y hy => ?_⟩
  let L := fderiv ℝ f x
  let H : E → F := fun z => f z-L z
  let A := K ∩ closedBall x ‖y-x‖
  have hA : Convex ℝ A := hConvex.inter (convex_closedBall x ‖y-x‖)
  have hxA : x∈A := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hyA : y∈A := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  have hDiff (z : E) (hz : z∈A) : DifferentiableAt ℝ H z := by
    exact ((hf.contDiffAt (hD.mem_nhds (hKD hz.1))).differentiableAt (by simp)).sub
      L.differentiableAt
  have hBound (z : E) (hz : z∈A) : ‖fderiv ℝ H z‖≤C*‖y-x‖ := by
    have hzDiff := (hf.contDiffAt (hD.mem_nhds (hKD hz.1))).differentiableAt (by simp)
    have he : fderiv ℝ H z=fderiv ℝ f z-L :=
      (hzDiff.hasFDerivAt.sub L.hasFDerivAt).fderiv
    rw [he]
    exact (hLip x hx z hz.1).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hz.2) hC.le)
  have hb := hA.norm_image_sub_le_of_norm_fderiv_le hDiff hBound hxA hyA
  have he : f y-f x-(fderiv ℝ f x) (y-x)=H y-H x := by
    dsimp only [H,L]
    rw [map_sub]
    abel
  rw [he]
  exact hb.trans_eq (by ring)

end WeightedCalderon.DistributionRegularity
end
