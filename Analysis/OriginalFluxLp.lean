module

public import FluxContinuity
public import GraphDistribution
public import WeakProblemBridge

/-!
# The literal original weighted p-flux belongs to the actual dual Lp space

For every p>1, the actual Lp weak gradient and bounded measurable weight
imply the genuine dual-exponent flux membership. The singular range is
included by the actual flux norm identity at zero. No continuity of the
weak gradient is assumed. Reuse: Mathlib norm powers, Lp domination and
ENNReal Holder conjugates; the previously attributed actual flux proof.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem original_flux_memLp_dual_of_bounded_weight {n : ℕ}
    {μ : Measure (Space n)} (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : AEStronglyMeasurable γ μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, |γ x| ≤ C) (ha : MemLp a (ENNReal.ofReal p) μ) :
    MemLp (fun x => flux p (γ x) (a x))
      (GraphDistribution.dualExponent (ENNReal.ofReal p)) μ := by
  let P := ENNReal.ofReal p
  let Q := GraphDistribution.dualExponent P
  have hP : (1 : ENNReal) ≤ P := by
    dsimp only [P]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  letI : ENNReal.HolderConjugate P Q := GraphDistribution.holder_dualExponent hP
  have he : ENNReal.ofReal p / ENNReal.ofReal (p-1) = Q := by
    apply inv_injective
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inr (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < p))))]
    rw [div_eq_mul_inv, ENNReal.ofReal_sub p (by norm_num : (0 : ℝ) ≤ 1), ENNReal.ofReal_one]
    exact ENNReal.HolderConjugate.sub_one_mul_inv P Q ENNReal.ofReal_ne_top
  have hpow : MemLp (fun x => ‖a x‖ ^ (p-1)) Q μ := by
    have h := ha.norm_rpow_div (ENNReal.ofReal (p-1))
    simpa only [he, ENNReal.toReal_ofReal (by linarith : 0 ≤ p-1)] using h
  have hu : AEStronglyMeasurable (fun x => flux p 1 (a x)) μ :=
    (continuous_flux_unit p hp).comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => flux p (γ x) (a x)) μ := by
    convert! hγ.fun_smul hu using 1
    funext x
    simp only [flux, one_mul, smul_smul]
  apply (hpow.const_mul C).mono' hm
  filter_upwards [hC] with x hx
  have hf : flux p (γ x) (a x) = γ x • flux p 1 (a x) := by
    simp only [flux, one_mul, Pi.smul_apply, smul_smul]
  rw [hf, norm_smul, Real.norm_eq_abs, norm_flux_unit_of_gt_one p hp]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (norm_nonneg _) _)

theorem original_flux_memLp_dual_of_smooth_weight {n : ℕ}
    (D : SmoothBoundedDomain n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (a : Space n → Space n) (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)) :
    MemLp (fun x => flux p (γ x) (a x))
      (GraphDistribution.dualExponent (ENNReal.ofReal p)) (domainMeasure D.carrier) := by
  obtain ⟨C,_,hC⟩ := hγ.bounded_on_closure D
  apply original_flux_memLp_dual_of_bounded_weight p hp γ a hγ.aestronglyMeasurable C ?_ ha
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)


end WeightedCalderon.CriticalRegularity
