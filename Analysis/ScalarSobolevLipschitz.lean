module

public import ScalarSobolevReaction

/-!
# Lipschitz bound for the actual scalar Sobolev Taylor remainder

The proof specializes the attributed PDEAtlas averaged-derivative operator.
Its constant is fixed on the unit ball of a finite Sobolev family and does
not depend on the radius of the smaller correction ball.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.Composition
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

theorem exists_scalarSobolevReaction_remainder_lipschitz
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (r : ℝ) (hd : HasDerivAt f r 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ∀ U V : WholeHk n k, ‖U‖ ≤ ρ → ‖V‖ ≤ ρ →
        ‖(scalarSobolevReaction hk f hf hf0 U - r • U) -
          (scalarSobolevReaction hk f hf hf0 V - r • V)‖ ≤
            C * ρ * ‖U - V‖ := by
  let g := scalarReactionFamily f
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := scalarReactionFamily_contDiff f hf
  let G := finiteComposition hk (contDiff_differenceReaction hg)
    (show differenceReaction g 0 = 0 from averagedDerivative_zero g 0 0)
  obtain ⟨C, hC⟩ := exists_lipschitzOn_finiteComposition hk
    (contDiff_differenceReaction hg)
    (show differenceReaction g 0 = 0 from averagedDerivative_zero g 0 0) 1
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro ρ hρ hρ1 U V hU hV
  by_cases hUV : U = V
  · subst V
    simp
  have hs : 0 < ‖U - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUV)
  let s := ‖U - V‖
  let Uf : Fin 1 → WholeHk n k := fun _ => U
  let Vf : Fin 1 → WholeHk n k := fun _ => V
  let W : Fin 1 → WholeHk n k := fun _ => s⁻¹ • (U - V)
  let A : Fin 3 × Fin 1 → WholeHk n k := fun ji => ![Uf, Vf, W] ji.1 ji.2
  let B : Fin 3 × Fin 1 → WholeHk n k :=
    fun ji => ![0, 0, W] ji.1 ji.2
  have hunit : ‖s⁻¹ • (U - V)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs.ne']
  have hA : A ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro ⟨j, i⟩
    fin_cases j
    · change ‖U‖ ≤ 1
      exact hU.trans hρ1
    · change ‖V‖ ≤ 1
      exact hV.trans hρ1
    · change ‖s⁻¹ • (U - V)‖ ≤ 1
      exact hunit.le
  have hB : B ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro ⟨j, i⟩
    fin_cases j
    · change ‖(0 : WholeHk n k)‖ ≤ 1
      simp
    · change ‖(0 : WholeHk n k)‖ ≤ 1
      simp
    · change ‖s⁻¹ • (U - V)‖ ≤ 1
      exact hunit.le
  have hAB : dist A B ≤ ρ := by
    apply (dist_pi_le_iff hρ).mpr
    rintro ⟨j, i⟩
    fin_cases j
    · change dist U 0 ≤ ρ
      simpa only [dist_zero_right] using hU
    · change dist V 0 ≤ ρ
      simpa only [dist_zero_right] using hV
    · change dist (W i) (W i) ≤ ρ
      simpa only [dist_self] using hρ
  have hfdiff : Uf - Vf = (fun _ : Fin 1 => U - V) := rfl
  have hdiff :
      scalarSobolevReaction hk f hf hf0 U -
        scalarSobolevReaction hk f hf hf0 V = s • G A := by
    have hh : ‖Uf - Vf‖ ≠ 0 := by
      rw [hfdiff, norm_singleton_family]
      exact hs.ne'
    have he : ‖Uf - Vf‖ = s := by
      rw [hfdiff, norm_singleton_family]
    have hw : ‖Uf - Vf‖⁻¹ • (Uf - Vf) = W := by
      rw [he]
      rfl
    change finiteComposition hk hg hf0 Uf - finiteComposition hk hg hf0 Vf = _
    simpa only [he, hw] using!
      finiteComposition_sub_eq_smul hk hg hf0 Uf Vf hh
  have hlin : G B = r • (s⁻¹ • (U - V)) := by
    have hb : G B = finiteCompositionDerivative hk hg
        (0 : Fin 1 → WholeHk n k) W :=
      (finiteCompositionDerivative_eq_differenceReaction hk hg 0 W).symm
    rw [hb]
    exact scalarSobolevReaction_derivative_zero hk f hf r hd (s⁻¹ • (U - V))
  have hlin' : s • G B = r • (U - V) := by
    rw [hlin, smul_smul, smul_smul]
    have hsz : s ≠ 0 := hs.ne'
    rw [show s * r * s⁻¹ = r by
      calc
        s * r * s⁻¹ = (s * s⁻¹) * r := by ring
        _ = r := by rw [mul_inv_cancel₀ hsz, one_mul]]
  have heq :
      (scalarSobolevReaction hk f hf hf0 U - r • U) -
        (scalarSobolevReaction hk f hf hf0 V - r • V) =
          s • (G A - G B) := by
    rw [smul_sub, ← hdiff, hlin']
    module
  have hG : ‖G A - G B‖ ≤ (C : ℝ) * ρ := by
    simpa only [dist_eq_norm] using (hC.dist_le_mul A hA B hB).trans
      (mul_le_mul_of_nonneg_left hAB C.coe_nonneg)
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left hG hs.le).trans_eq (by dsimp [s]; ring)


end

end WeightedCalderon.Nonlinear
