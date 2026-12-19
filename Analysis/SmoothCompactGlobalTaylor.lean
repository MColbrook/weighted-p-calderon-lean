module
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic

/-! Genuine uniform Taylor budget from a smooth compact scalar datum.
The derivative Lipschitz constant is CONSTRUCTED from compactness of the actual
second Frechet derivative. The actual convex mean-value inequality proves the
quadratic remainder at EVERY moving centre. No Taylor or Hessian certificate.
Codex AI, reusing attributed Mathlib calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem exists_smooth_compact_global_derivative_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0,0<K ∧ LipschitzWith K (fderiv ℝ f) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
  have hf1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    hf1.continuous_fderiv (by simp)
  have hfc1 : HasCompactSupport (fderiv ℝ f) := hfc.fderiv (𝕜 := ℝ)
  have hfc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hfc1.fderiv (𝕜 := ℝ)
  have hNorm : Continuous (fun x : E => ‖fderiv ℝ (fderiv ℝ f) x‖) := hf2.norm
  have hNormSupport : HasCompactSupport (fun x : E => ‖fderiv ℝ (fderiv ℝ f) x‖) := hfc2.norm
  obtain ⟨B,hBabs⟩ := hNorm.bounded_above_of_compact_support hNormSupport
  have hB : ∀ x : E,‖fderiv ℝ (fderiv ℝ f) x‖≤B := by
    intro x
    simpa only [norm_norm] using hBabs x
  let K : ℝ≥0 := ⟨max B 1,by positivity⟩
  have hKcoe : (K : ℝ)=max B 1 := rfl
  have hK : 0<K := by
    change (0 : ℝ)<max B 1
    exact lt_max_of_lt_right zero_lt_one
  refine ⟨K,hK,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z (_hz : z∈(Set.univ : Set E)) => (hf1.differentiable (by simp)).differentiableAt)
    (fun z _ => (hB z).trans (le_max_left B 1)) convex_univ (mem_univ y) (mem_univ x)
  rw [hKcoe]
  simpa only [dist_eq_norm] using hh

theorem exists_smooth_compact_global_quadratic_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0,0<K ∧ ∀ x y : E,
      ‖f y-f x-fderiv ℝ f x (y-x)‖≤(K : ℝ)*‖y-x‖^2 := by
  obtain ⟨K,hK,hLip⟩ := exists_smooth_compact_global_derivative_lipschitz f hf hfc
  refine ⟨K,hK,?_⟩
  intro x y
  let d : ℝ := ‖y-x‖
  have hd : 0≤d := norm_nonneg _
  have hBound : ∀ z∈closedBall x d,
      ‖fderiv ℝ f z-fderiv ℝ f x‖≤(K : ℝ)*d := by
    intro z hz
    have hb : ‖fderiv ℝ f z-fderiv ℝ f x‖≤(K : ℝ)*dist z x := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul z x
    exact hb.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) K.coe_nonneg)
  have hy : y∈closedBall x d := by
    exact mem_closedBall.mpr (by simpa only [dist_eq_norm,d] using le_refl ‖y-x‖)
  calc
    _ ≤ ((K : ℝ)*d)*‖y-x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ => (hf.differentiable (by simp)).differentiableAt) hBound
        (convex_closedBall x d) (mem_closedBall_self hd) hy
    _ = _ := by dsimp only [d];ring

end WeightedCalderon.CriticalRegularity
