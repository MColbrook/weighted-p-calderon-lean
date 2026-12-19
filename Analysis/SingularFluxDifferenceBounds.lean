module

public import FluxDifferenceBounds

/-! Actual local flux-quotient domination for 1<p<2. The segment stays in
the regular set by an explicit smallness inequality. The derivative and
vector mean-value bound are genuine checked results, not PDE assumptions. -/

@[expose] public section

namespace WeightedCalderon

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem flux_sub_norm_le_singular_regular (p γ : ℝ) (hp2 : p < 2) (hγ : 0 ≤ γ)
    (a d : E) (ha : a ≠ 0) (hsmall : ‖d‖ ≤ ‖a‖ / 2) :
    ‖flux p γ (a + d) - flux p γ a‖ ≤
      γ * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖d‖ := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsmall' : ‖d‖ < ‖a‖ := by linarith
  have hcoef : 0 ≤ γ * (1 + |p - 2|) := mul_nonneg hγ (by positivity)
  have hpath (s : ℝ) : HasDerivAt (fun r : ℝ => a + r • d) d s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const d).const_add a
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ => flux p γ (a + r • d))
        (fluxDerivative p γ (a + s • d) d) (Icc (0 : ℝ) 1) s := by
    convert! ((hasFDerivAt_flux p γ (a + s • d)
      (regular_segment_ne_zero a d hsmall' hs)).comp_hasDerivAt s (hpath s)).hasDerivWithinAt using 1
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖fluxDerivative p γ (a + s • d) d‖ ≤
        γ * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖d‖ := by
    have hss : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.le
    have hsd : ‖s • d‖ ≤ ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg d]
    have htri : ‖a‖ ≤ ‖a + s • d‖ + ‖s • d‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (a + s • d) (s • d)
    have hlo : ‖a‖ / 2 ≤ ‖a + s • d‖ := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hapos) hlo (sub_neg.mpr hp2).le
    exact (fluxDerivative_norm_le p γ hγ _ d (regular_segment_ne_zero a d hsmall' hss)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoef) (norm_nonneg d))
  simpa only [one_smul, zero_smul, add_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

theorem secondRemainderGradient_norm_le_singular_regular (p γ t : ℝ) (hp2 : p < 2) (hγ : 0 ≤ γ)
    (ht : t ≠ 0) (a b : E) (ha : a ≠ 0) (hsmall : |t| * ‖b‖ ≤ ‖a‖ / 2) :
    ‖secondRemainderGradient p γ t a b‖ ≤
      2 * γ * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖b‖ := by
  have hd : ‖t • b‖ ≤ ‖a‖ / 2 := by simpa only [norm_smul, Real.norm_eq_abs] using hsmall
  have hflux := flux_sub_norm_le_singular_regular p γ hp2 hγ a (t • b) ha hd
  have habs : 0 < |t| := abs_pos.mpr ht
  rw [secondRemainderGradient, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 / |t|) * (γ * (1 + |p - 2|) * (‖a‖ / 2) ^ (p - 2) * ‖t • b‖) :=
      mul_le_mul_of_nonneg_left hflux (div_nonneg (by norm_num) habs.le)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs]; field_simp [habs.ne']

end WeightedCalderon
