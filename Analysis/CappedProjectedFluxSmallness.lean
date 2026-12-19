module

public import CappedRelativeFluxSmallness

/-! True cap-uniform smallness of a contractive projected flux.
For p<2, monotonicity of the actual rational radial base compares the
projected weighted vector with the genuine flux of the projected state.
For p>=2 the true upper radial scale suffices. The same outside constant
precedes every cap/amplitude/shrink factor and every contractive CLM.
No numerical absolute tensor bound at zero, geometric alignment, boundary
trace smallness or source oscillation is assumed or inferred.
Reuse attributed actual capped flux growth and real-power calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem cappedGradientBase_mono_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε L : ℝ) (hL : 0<L) (a b : E) (hab : ‖a‖≤‖b‖) :
    cappedGradientBase ε L a≤cappedGradientBase ε L b := by
  have ha : 0<L+‖a‖^2 := by positivity
  have hb : 0<L+‖b‖^2 := by positivity
  have hsq : ‖a‖^2≤‖b‖^2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  unfold cappedGradientBase
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ ha hb).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg L)]

theorem capped_flux_contractive_projection_bound_of_nonpositive_exponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε L : ℝ) (hp : p≤2) (hε : 0<ε) (hL : 0<L)
    (P : E→L[ℝ]E) (hP : ‖P‖≤1) (a : E) :
    ‖P (cappedRegularizedFlux p 1 ε L a)‖≤
      ‖cappedRegularizedFlux p 1 ε L (P a)‖ := by
  have hnorm : ‖P a‖≤‖a‖ :=
    (P.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg a)).trans_eq (one_mul _))
  have hb := cappedGradientBase_mono_of_norm_le ε L hL (P a) a hnorm
  have hr : (p-2)/2≤0 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos
    (cappedGradientBase_pos ε L hε hL (P a)) hb hr
  have hba := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) ((p-2)/2)
  have hbp := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL (P a)) ((p-2)/2)
  simp only [cappedRegularizedFlux,one_mul,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hba,abs_of_pos hbp]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

theorem exists_uniform_capped_projected_flux_smallness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ P : E→L[ℝ]E,‖P‖≤1 →
      ∀ a : E,‖a‖≤μ → ‖P a‖≤δ*μ →
        ‖P (cappedRegularizedFlux p 1 ε L a)‖ ≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨Cf,hCf,hFlux⟩ := exists_uniform_capped_flux_small_amplitude_bound (E := E) p B hp
  let C := Cf+1
  have hC : 0<C := by dsimp only [C];linarith
  have hC1 : 1≤C := by dsimp only [C];linarith
  have hCfC : Cf≤C := by dsimp only [C];linarith
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 P hP a ha hPa
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hσ : 0<(ε+μ^2)^((p-2)/2) := Real.rpow_pos_of_pos (by positivity) _
  by_cases hp2 : 2≤p
  · have hβ : min (1 : ℝ) (p-1)=1 := min_eq_left (by linarith)
    have hb := (cappedGradientBase_le_epsilon_norm_sq ε L hLp a).trans
      (show ε+‖a‖^2≤ε+μ^2 by nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2])
    have hpow := Real.rpow_le_rpow
      (cappedGradientBase_pos ε L hε hLp a).le hb (show 0≤(p-2)/2 by linarith)
    have hba := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp a) ((p-2)/2)
    simp only [cappedRegularizedFlux,one_mul,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos hba,hβ,Real.rpow_one]
    calc
      _ ≤ ((ε+μ^2)^((p-2)/2))*(δ*μ) :=
        mul_le_mul hpow hPa (norm_nonneg _) hσ.le
      _ ≤ C*δ*((ε+μ^2)^((p-2)/2))*μ := by
        have hh := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hσ.le (mul_nonneg hδ hμ.le))
        nlinarith only [hh]
  · have hh := (capped_flux_contractive_projection_bound_of_nonpositive_exponent
      p ε L (by linarith) hε hLp P hP a).trans
        (hFlux μ ε L δ hμ hμB hε hL hδ hδ1 (P a) hPa)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfC
        (Real.rpow_nonneg hδ _)) hσ.le) hμ.le)

end WeightedCalderon.CriticalRegularity
