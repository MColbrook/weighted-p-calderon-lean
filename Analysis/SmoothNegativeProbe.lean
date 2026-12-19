module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Bounded

/-! A genuinely smooth, monotone, one-Lipschitz negative probe fixing
zero and strictly negative at every negative input. Compactness of its
actual derivative supplies the normalization; no slope bound is assumed.
Reuse: Mathlib smoothTransition (Gouëzel/Kudryashov, Apache-2.0).
New normalization proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open Filter Set
open scoped Topology

 def negativeProbe (t : ℝ) : ℝ := -Real.smoothTransition (-t)

 theorem negativeProbe_smooth : ContDiff ℝ (⊤ : ℕ∞) negativeProbe :=
  (Real.smoothTransition.contDiff.comp contDiff_id.neg).neg

 theorem negativeProbe_nonpos (t : ℝ) : negativeProbe t ≤ 0 :=
  neg_nonpos.mpr (Real.smoothTransition.nonneg _)

 theorem negativeProbe_neg {t : ℝ} (ht : t < 0) : negativeProbe t < 0 :=
  neg_neg_of_pos (Real.smoothTransition.pos_of_pos (neg_pos.mpr ht))

 private theorem negativeProbe_derivative_bounded : ∃ B : ℝ, 0 < B ∧ ∀ t, |deriv negativeProbe t| ≤ B := by
  have hd : Continuous (deriv negativeProbe) := negativeProbe_smooth.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn : ContinuousOn (deriv negativeProbe) (Icc (-1 : ℝ) 0))
  refine ⟨|B|+1,by positivity,fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 0
  · have hb : |deriv negativeProbe t| ≤ B := by simpa only [Real.norm_eq_abs] using hB t ht
    exact hb.trans ((le_abs_self B).trans (by linarith))
  · have hzero : deriv negativeProbe t = 0 := by
      rcases lt_or_ge t (-1) with hleft | hleft
      · have heq : negativeProbe =ᶠ[𝓝 t] fun _ => (-1 : ℝ) := by
          filter_upwards [gt_mem_nhds hleft] with s hs
          change -Real.smoothTransition (-s) = -1
          rw [Real.smoothTransition.one_of_one_le (by linarith)]
        exact ((hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq heq).deriv
      · have hright : 0 < t := by
          by_contra hn
          exact ht ⟨hleft,le_of_not_gt hn⟩
        have heq : negativeProbe =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hright] with s hs
          change -Real.smoothTransition (-s) = 0
          rw [Real.smoothTransition.zero_of_nonpos (by linarith),neg_zero]
        exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv
    rw [hzero,abs_zero]
    positivity

 theorem exists_normalized_negative_probe :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ F 0 = 0 ∧ Monotone F ∧
      (∀ t, F t ≤ 0) ∧ (∀ t < 0, F t < 0) ∧
      LipschitzWith 1 F ∧ (∀ t, |deriv F t| ≤ 1) := by
  obtain ⟨B,hB,hbound⟩ := negativeProbe_derivative_bounded
  let F : ℝ → ℝ := fun t => negativeProbe t / B
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := negativeProbe_smooth.div_const B
  have hD (t : ℝ) : HasDerivAt F (deriv negativeProbe t / B) t :=
    (negativeProbe_smooth.differentiable (by simp) t).hasDerivAt.div_const B
  have hFD (t : ℝ) : |deriv F t| ≤ 1 := by
    rw [(hD t).deriv,abs_div,abs_of_pos hB]
    exact (div_le_one hB).mpr (hbound t)
  have hLip : LipschitzWith 1 F := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    exact_mod_cast (show ‖deriv F t‖ ≤ (1 : ℝ) by simpa only [Real.norm_eq_abs] using hFD t)
  refine ⟨F,hF,?_,?_,?_,?_,hLip,hFD⟩
  · simp only [F,negativeProbe,neg_zero,Real.smoothTransition.zero,zero_div]
  · intro s t hst
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.smoothTransition.monotone (neg_le_neg hst))) hB.le
  · intro t
    exact div_nonpos_of_nonpos_of_nonneg (negativeProbe_nonpos t) hB.le
  · intro t ht
    exact div_neg_of_neg_of_pos (negativeProbe_neg ht) hB

end WeightedCalderon.GreenSource
end
