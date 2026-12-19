module
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

/-! Actual radial bounds for signed reflection at a fixed boundary centre.
Codex AI; attributed Mathlib isometry, Holder and norm calculus.
Odd entries require the genuine fixed-centre parity compatibility. No
pairwise Holder continuity across the reflecting plane is asserted. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem radial_bound_signed_reflection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗᵢ[ℝ] E) (ell : E → ℝ) (P : E)
    (hT : T P = P) (hEll : ∀ x, ell (T x) = -ell x)
    (hP : ell P = 0) (rho : ℝ) (hRho : 0 < rho)
    (f : E → F) (s : ℝ) (hs : |s| = 1) (hsP : s • f P = f P)
    (C a : ℝ≥0)
    (hf : ∀ y ∈ {y | 0 ≤ ell y} ∩ ball P rho,
      ‖f y - f P‖ ≤ (C : ℝ) * dist y P ^ (a : ℝ)) :
    ∀ x ∈ ball P rho,
      ‖(if ell x < 0 then s • f (T x) else f x) - f P‖ ≤
        (C : ℝ) * dist x P ^ (a : ℝ) := by
  intro x hx
  have hdist : dist (T x) P = dist x P := by
    calc
      dist (T x) P = dist (T x) (T P) := by rw [hT]
      _ = dist x P := T.dist_map x P
  by_cases hn : ell x < 0
  · rw [if_pos hn]
    have hTx : T x ∈ {y | 0 ≤ ell y} ∩ ball P rho := by
      refine ⟨?_, ?_⟩
      · change 0 ≤ ell (T x)
        rw [hEll x]
        linarith
      · simpa only [mem_ball, hdist] using hx
    calc
      ‖s • f (T x) - f P‖ = ‖s • (f (T x) - f P)‖ := by
        rw [smul_sub, hsP]
      _ = ‖f (T x) - f P‖ := by
        rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
      _ ≤ (C : ℝ) * dist (T x) P ^ (a : ℝ) := hf (T x) hTx
      _ = _ := by rw [hdist]
  · rw [if_neg hn]
    exact hf x ⟨le_of_not_gt hn, hx⟩

theorem radial_bound_signed_reflection_of_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗᵢ[ℝ] E) (ell : E → ℝ) (P : E)
    (hT : T P = P) (hEll : ∀ x, ell (T x) = -ell x)
    (hP : ell P = 0) (rho : ℝ) (hRho : 0 < rho)
    (f : E → F) (s : ℝ) (hs : |s| = 1) (hsP : s • f P = f P)
    (C a : ℝ≥0)
    (hf : HolderOnWith C a f ({y | 0 ≤ ell y} ∩ ball P rho)) :
    ∀ x ∈ ball P rho,
      ‖(if ell x < 0 then s • f (T x) else f x) - f P‖ ≤
        (C : ℝ) * dist x P ^ (a : ℝ) := by
  apply radial_bound_signed_reflection T ell P hT hEll hP rho hRho f s hs hsP C a
  intro y hy
  have hPc : P ∈ {y | 0 ≤ ell y} ∩ ball P rho :=
    ⟨by change 0 ≤ ell P; rw [hP], mem_ball_self hRho⟩
  simpa only [dist_eq_norm] using hf.dist_le hy hPc

theorem radial_bound_centered_signed_reflection_of_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗᵢ[ℝ] E) (ell : E → ℝ) (P : E)
    (hT : T P = P) (hEll : ∀ x, ell (T x) = -ell x)
    (hP : ell P = 0) (rho : ℝ) (hRho : 0 < rho)
    (f : E → F) (s : ℝ) (hs : |s| = 1) (C a : ℝ≥0)
    (hf : HolderOnWith C a f ({y | 0 ≤ ell y} ∩ ball P rho)) :
    ∀ x ∈ ball P rho,
      ‖if ell x < 0 then s • (f (T x) - f P) else f x - f P‖ ≤
        (C : ℝ) * dist x P ^ (a : ℝ) := by
  have hPc : P ∈ {y | 0 ≤ ell y} ∩ ball P rho :=
    ⟨by change 0 ≤ ell P; rw [hP], mem_ball_self hRho⟩
  have h := radial_bound_signed_reflection T ell P hT hEll hP rho hRho
    (fun y => f y - f P) s hs (by simp) C a (by
      intro y hy
      simpa only [sub_self, sub_zero, dist_eq_norm] using hf.dist_le hy hPc)
  simpa only [sub_self, sub_zero] using h

end WeightedCalderon.CriticalRegularity
