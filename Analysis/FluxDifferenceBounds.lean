module

public import SecondVariation
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual flux difference bounds at regular backgrounds

The operator bound follows directly from the actual rank-one derivative
and Cauchy--Schwarz. The finite-difference estimate uses Mathlib's
kernel-checked vector mean-value inequality on the actual segment.
It supplies domination for localised supporting-plane tests in the
reduced second-variation argument; no PDE regularity is presumed.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace WeightedCalderon

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fluxDerivative_norm_le (p γ : ℝ) (hγ : 0 ≤ γ) (a b : E) (ha : a ≠ 0) :
    ‖fluxDerivative p γ a b‖ ≤ γ * (1 + |p - 2|) * ‖a‖ ^ (p - 2) * ‖b‖ := by
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hq : 0 ≤ γ * ‖a‖ ^ (p - 2) := mul_nonneg hγ (Real.rpow_nonneg hr.le _)
  have hinner : |⟪a, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have hterm : ‖((p - 2) * ⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a‖ ≤ |p - 2| * ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖a‖)]
    calc
      _ ≤ (|p - 2| * (‖a‖ * ‖b‖) / ‖a‖ ^ 2) * ‖a‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (abs_nonneg _))
            (sq_nonneg _)) hr.le
      _ = |p - 2| * ‖b‖ := by field_simp [hr.ne']
  rw [fluxDerivative_apply, linearizedAction, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
  calc
    _ ≤ (γ * ‖a‖ ^ (p - 2)) *
        (‖b‖ + ‖((p - 2) * ⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hq
    _ ≤ (γ * ‖a‖ ^ (p - 2)) * (‖b‖ + |p - 2| * ‖b‖) :=
      mul_le_mul_of_nonneg_left (show ‖b‖ + ‖((p - 2) * ⟪a, b⟫_ℝ / ‖a‖ ^ 2) • a‖ ≤
        ‖b‖ + |p - 2| * ‖b‖ by linarith) hq
    _ = _ := by ring

theorem fluxDerivative_opNorm_le (p γ : ℝ) (hγ : 0 ≤ γ) (a : E) (ha : a ≠ 0) :
    ‖fluxDerivative p γ a‖ ≤ γ * (1 + |p - 2|) * ‖a‖ ^ (p - 2) := by
  refine (fluxDerivative p γ a).opNorm_le_bound ?_ ?_
  · exact mul_nonneg (mul_nonneg hγ (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro b
    exact fluxDerivative_norm_le p γ hγ a b ha

theorem regular_segment_ne_zero (a d : E) (hsmall : ‖d‖ < ‖a‖)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s • d ≠ 0 := by
  intro heq
  have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hnorm : ‖a‖ = ‖s • d‖ := by
    have heq' : a = -(s • d) := eq_neg_of_add_eq_zero_left heq
    rw [heq', norm_neg]
  have hsd : ‖s • d‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg d]
  linarith

theorem flux_sub_norm_le_regular (p γ : ℝ) (hp : 2 ≤ p) (hγ : 0 ≤ γ)
    (a d : E) (hsmall : ‖d‖ < ‖a‖) :
    ‖flux p γ (a + d) - flux p γ a‖ ≤
      γ * (1 + |p - 2|) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ := by
  let R : ℝ := ‖a‖ + ‖d‖
  have hcoef : 0 ≤ γ * (1 + |p - 2|) := mul_nonneg hγ (by positivity)
  have hpath (s : ℝ) : HasDerivAt (fun r : ℝ => a + r • d) d s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const d).const_add a
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ => flux p γ (a + r • d))
        (fluxDerivative p γ (a + s • d) d) (Icc (0 : ℝ) 1) s := by
    convert! ((hasFDerivAt_flux p γ (a + s • d)
      (regular_segment_ne_zero a d hsmall hs)).comp_hasDerivAt s (hpath s)).hasDerivWithinAt using 1
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖fluxDerivative p γ (a + s • d) d‖ ≤ γ * (1 + |p - 2|) * R ^ (p - 2) * ‖d‖ := by
    have hss : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.le
    have hnorm : ‖a + s • d‖ ≤ R := by
      calc
        _ ≤ ‖a‖ + ‖s • d‖ := norm_add_le _ _
        _ ≤ R := by rw [norm_smul, Real.norm_eq_abs]; dsimp [R]; nlinarith [norm_nonneg d]
    have hpow : ‖a + s • d‖ ^ (p - 2) ≤ R ^ (p - 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (sub_nonneg.mpr hp)
    exact (fluxDerivative_norm_le p γ hγ _ d (regular_segment_ne_zero a d hsmall hss)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoef) (norm_nonneg d))
  simpa only [one_smul, zero_smul, add_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

theorem secondRemainderGradient_norm_le_regular (p γ t : ℝ) (hp : 2 ≤ p) (hγ : 0 ≤ γ)
    (ht : t ≠ 0) (a b : E) (hsmall : |t| * ‖b‖ < ‖a‖) :
    ‖secondRemainderGradient p γ t a b‖ ≤
      2 * γ * (1 + |p - 2|) * (‖a‖ + |t| * ‖b‖) ^ (p - 2) * ‖b‖ := by
  have hd : ‖t • b‖ < ‖a‖ := by simpa only [norm_smul, Real.norm_eq_abs] using hsmall
  have hflux := flux_sub_norm_le_regular p γ hp hγ a (t • b) hd
  have habs : 0 < |t| := abs_pos.mpr ht
  rw [secondRemainderGradient, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 / |t|) * (γ * (1 + |p - 2|) * (‖a‖ + ‖t • b‖) ^ (p - 2) * ‖t • b‖) :=
      mul_le_mul_of_nonneg_left hflux (div_nonneg (by norm_num) habs.le)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs]; field_simp [habs.ne']

end WeightedCalderon
