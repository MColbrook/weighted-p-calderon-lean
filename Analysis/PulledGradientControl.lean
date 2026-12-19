module

public import ParametricCompositionBounds

/-!
# Uniform noncriticality of the actual pulled normalized gradient

This proves the cutoff-removal hypothesis after the actual inverse map,
on every compact target set and one uniform small h interval. The
independent-variable vector family is genuinely smooth and periodic.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

theorem pulled_normalizedGradient_uniform_nonvanishing (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε →
      ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
          ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h)‖ := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
  have hQ : ContDiff ℝ ∞ Q := normalizedGradientFamily_contDiff 0 1 ell theta _
    C.ell_smooth C.theta_smooth (finiteProfileFamily_contDiff p hp v hv M)
  have hQp : IsFastPeriodicFamily (profilePeriod p) Q :=
    normalizedGradientFamily_periodic 0 1 (profilePeriod p) ell theta _ (finiteProfileFamily_periodic p hp v hvp M)
  let Φ : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)) := fun z =>
    Q ((euclideanAverageInverseCLM n p z.1.1 + z.2 • R z, flattenInverse p z.1.2), z.2)
  have hslow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      euclideanAverageInverseCLM n p z.1.1 + z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add (contDiff_snd.smul hR)
  have hΦ : ContDiff ℝ ∞ Φ := by
    convert! hQ.comp ((hslow.prodMk ((flattenInverse_contDiff p).comp contDiff_fst.snd)).prodMk contDiff_snd) using 1
  have hΦp : IsFastPeriodicFamily (flattenFastPeriod p) Φ := by
    intro h y s
    have hRvalue : R ((y, s + flattenFastPeriod p), h) = R ((y, s), h) := by convert! hRp h y s using 1
    change Q ((euclideanAverageInverseCLM n p y + h • R ((y, s + flattenFastPeriod p), h),
      flattenInverse p (s + flattenFastPeriod p)), h) = _
    rw [hRvalue, flattenInverse_period_shift p hp]
    exact hQp _ _ _
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hi := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hi
  have hΦ0 (y : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
      Φ ((y, s), 0) = euclideanWaveVector p hp 0 1 (flattenInverse p s) := by
    exact normalizedGradientFamily_zero_of_leading p hp 0 1 ell theta _
      (finiteProfileFamily_at_zero p hp v M) _ _
  obtain ⟨η, hη, hnonzero⟩ := PeriodicBounds.exists_uniform_nonvanishing K hK
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp) Φ hΦ.continuous
    (fun h y hy => hΦp h y) (profileCutoffRadius p) (profileCutoffRadius_pos p) (by
      intro y hy s
      rw [hΦ0 y s, euclideanWaveVector_norm p hp 0 1 h01]
      have hr := phaseRadius_lower_bound p hp (flattenInverse p s)
      unfold profileCutoffRadius
      linarith)
  refine ⟨min δ η, lt_min hδ hη, (min_le_left _ _).trans_lt hδR, fun h hh hs hsmall y hy => ?_⟩
  have hhδ : |h| ≤ δ := by rw [abs_of_pos hh]; exact (lt_of_lt_of_le hs (min_le_left _ _)).le
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp hhδ⟩
  have hinv := correctedFlattenInverse_decomposition n p hp ell theta C h hh.ne' hsmall y
  rw [← hEq (y, h) hyV (y 1 / h)] at hinv
  have hvalue : Φ ((y, y 1 / h), h) = Q
      ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h) := by
    dsimp only [Φ]
    rw [← hinv]
  change profileCutoffRadius p < ‖Q
    ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h)‖
  rw [← hvalue]
  exact hnonzero y hy (y 1 / h) h (by rw [abs_of_pos hh]; exact lt_of_lt_of_le hs (min_le_right _ _))

end

end WeightedCalderon.Profile
