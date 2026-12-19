module

public import CappedRelativeFluxScale

/-! Actual small-amplitude control at the ORIGINAL constitutive scale.
The real epsilon used by cappedGradientBase is retained literally.
One outside constant precedes every cap, amplitude and shrink factor.
Both real p>1 ranges are proved, including shrink factor zero.
This controls the true flux near zero; it does not assert a uniform
absolute tensor bound or complete boundary oscillation.
Reuse attributed cap-relative flux growth and pinned real-power calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

theorem capped_relative_scale_shrink (p ε μ δ : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hμ : 0 < μ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((ε+(δ*μ)^2)^((p-2)/2))*(δ*μ) ≤
      δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  by_cases hδ0 : δ=0
  · subst δ
    have hβ : 0 < min (1 : ℝ) (p-1) := lt_min zero_lt_one (by linarith)
    simp [Real.zero_rpow hβ.ne']
  have hδp : 0<δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have hden : 0<ε+μ^2 := by positivity
  have hbase : 0<ε+(δ*μ)^2 := by positivity
  by_cases hp2 : 2≤p
  · have hβ : min (1 : ℝ) (p-1)=1 := min_eq_left (by linarith)
    have hpow : (ε+(δ*μ)^2)^((p-2)/2) ≤ (ε+μ^2)^((p-2)/2) :=
      Real.rpow_le_rpow hbase.le
        (by nlinarith [pow_le_pow_left₀ hδ (hδ1) 2])
        (by linarith)
    rw [hβ,Real.rpow_one]
    calc
      _ ≤ ((ε+μ^2)^((p-2)/2))*(δ*μ) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hδ hμ.le)
      _ = _ := by ring
  · have hβ : min (1 : ℝ) (p-1)=p-1 := min_eq_right (by linarith)
    have hr : (p-2)/2≤0 := by linarith
    have hlow : δ^2*(ε+μ^2) ≤ ε+(δ*μ)^2 := by
      have hδsq : δ^2≤1 := by nlinarith [sq_nonneg δ]
      nlinarith [mul_le_mul_of_nonneg_right hδsq hε.le]
    have hlp : 0<δ^2*(ε+μ^2) := by positivity
    have hpow := Real.rpow_le_rpow_of_nonpos hlp hlow hr
    have hid :
        (δ^2*(ε+μ^2))^((p-2)/2)*(δ*μ)=
          δ^(p-1)*((ε+μ^2)^((p-2)/2))*μ := by
      rw [Real.mul_rpow (sq_nonneg δ) hden.le]
      have hs : (δ^2)^((p-2)/2)=δ^(2*((p-2)/2)) := by
        simpa using (Real.rpow_natCast_mul hδ 2 ((p-2)/2)).symm
      rw [hs]
      calc
        _ = (δ^(2*((p-2)/2))*δ)*((ε+μ^2)^((p-2)/2))*μ := by ring
        _ = δ^(2*((p-2)/2)+1)*((ε+μ^2)^((p-2)/2))*μ := by
          have hm : δ^(2*((p-2)/2))*δ=δ^(2*((p-2)/2)+1) := by
            simpa only [Real.rpow_one] using (Real.rpow_add hδp (2*((p-2)/2)) 1).symm
          rw [hm]
        _ = _ := by congr 2 <;> ring
    rw [hβ]
    exact (mul_le_mul_of_nonneg_right hpow (mul_nonneg hδ hμ.le)).trans_eq hid

theorem exists_uniform_capped_flux_small_amplitude_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ a : E,‖a‖≤δ*μ →
        ‖cappedRegularizedFlux p 1 ε L a‖ ≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨C,hC,hFlux⟩ := exists_uniform_capped_flux_relative_scale_bound (E := E) p B hp
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 a ha
  by_cases hδ0 : δ=0
  · have haz : ‖a‖≤0 := by simpa only [hδ0,zero_mul] using ha
    have ha0 : a=0 := norm_eq_zero.mp (le_antisymm haz (norm_nonneg a))
    subst a
    simp only [cappedRegularizedFlux,smul_zero,norm_zero]
    positivity
  have hδp : 0<δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have hδμ : 0<δ*μ := mul_pos hδp hμ
  have hδμB : δ*μ≤B := (mul_le_of_le_one_left hμ.le hδ1).trans hμB
  have hh := hFlux (δ*μ) ε L hδμ hδμB hε hL a ha
  have hs := mul_le_mul_of_nonneg_left (capped_relative_scale_shrink p ε μ δ hp hε hμ hδ hδ1) hC.le
  calc
    _ ≤ C*((ε+(δ*μ)^2)^((p-2)/2))*(δ*μ) := hh
    _ = C*(((ε+(δ*μ)^2)^((p-2)/2))*(δ*μ)) := by ring
    _ ≤ C*(δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ) := hs
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
