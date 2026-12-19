module

public import SmoothFlux
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A genuine smooth scalar power reaction for the Sobolev remainder

For every real r the reaction is globally smooth and agrees exactly with
(1+t)^r−1 on |t|≤1/2. It is constructed from the already proved smooth
flux regularization; no smooth extension or derivative is an assumed field.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Set Filter
open scoped ContDiff Topology

noncomputable section

theorem scalar_flux_eq_power (r s : ℝ) (hs : 0 < s) :
    flux (r + 1) 1 s = s ^ r := by
  unfold flux
  simp only [one_mul, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs]
  rw [show (r + 1) - 2 = r - 1 by ring]
  simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hs (r - 1) 1).symm

theorem exists_smooth_power_reaction (r : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ HasDerivAt f r 0 ∧
      ∀ t : ℝ, |t| ≤ 1 / 2 → f t = (1 + t) ^ r - 1 := by
  obtain ⟨J, hJ, hJagree, hJderiv⟩ :=
    Approximation.exists_smooth_flux_regularization (E := ℝ) (r + 1) (1 / 4) (by norm_num)
  let f : ℝ → ℝ := fun t => J (1 + t) - 1
  have hf : ContDiff ℝ ∞ f := by
    exact (hJ.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hagree (t : ℝ) (ht : |t| ≤ 1 / 2) : f t = (1 + t) ^ r - 1 := by
    have htlo := (abs_le.mp ht).1
    have hpos : 0 < 1 + t := by linarith
    have hnorm : 1 / 4 ≤ ‖(1 + t : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      linarith
    change J (1 + t) - 1 = _
    rw [hJagree _ hnorm, scalar_flux_eq_power r (1 + t) hpos]
  have hf0 : f 0 = 0 := by
    simpa using hagree 0 (by norm_num)
  have heq : f =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => (1 + t) ^ r - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    apply hagree t
    have habs : |t| < 1 / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using! ht
    exact habs.le
  have hb : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
  have hd : HasDerivAt (fun t : ℝ => (1 + t) ^ r - 1) r 0 := by
    convert! (hb.rpow_const (p := r) (Or.inl (by norm_num))).sub_const 1 using 1 <;> simp
  exact ⟨f, hf, hf0, hd.congr_of_eventuallyEq heq, hagree⟩


end

end WeightedCalderon.Nonlinear
