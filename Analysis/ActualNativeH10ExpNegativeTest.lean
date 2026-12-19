module
public import ActualNativeH10SmoothMultiplier
public import CappedWeightCalculus
/-! Actual H10 exp(-b) test with its true weak gradient and preserved room.
This uses the genuine zero-trace smooth multiplier, then identifies every
gradient row by the actual smooth exponential derivative. The room is arbitrary.
Reuse: pinned PDEAtlas native cutoff product rule and Mathlib differentiation.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem exists_actual_native_H10_exp_negative_test {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (V : Wkp0SpaceOn n 1 2 Ω) :
    ∃ W : Wkp0SpaceOn n 1 2 Ω,
      (baseCoordCLM W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => Real.exp (-b x)*baseCoordCLM V x) ∧
      (wkpGradientCLM (W : WkpSpaceOn n 1 2 Ω) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n Ω] (fun x => Real.exp (-b x) •
          (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x-baseCoordCLM V x • gradient b x)) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin n)),
        (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0) →
        (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM W x = 0) := by
  let a : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.exp (-b x)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := hb.neg.exp
  obtain ⟨W,hBase,hRows⟩ := exists_actual_native_H10_smooth_multiplier_on_bounded hΩ hΩb a ha V
  have hGradA (x : EuclideanSpace ℝ (Fin n)) :
      gradient a x = (-Real.exp (-b x)) • gradient b x := by
    have h := gradient_exp_neg_mul b (fun _ => 1) (hb.differentiable (by simp))
      (differentiable_const 1) x
    simpa only [a,mul_one,gradient_fun_const,one_smul,zero_sub,smul_neg,neg_smul] using h
  have hPartial (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
      PDE.partialDeriv i a x = -Real.exp (-b x)*PDE.partialDeriv i b x := by
    rw [← PDE.gradient_apply_eq_partialDeriv,hGradA]
    change -Real.exp (-b x)*(gradient b x) i = _
    rw [PDE.gradient_apply_eq_partialDeriv]
  refine ⟨W,hBase,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hRows,wkpGradientCLM_apply_ae (W : WkpSpaceOn n 1 2 Ω),
      wkpGradientCLM_apply_ae (V : WkpSpaceOn n 1 2 Ω)] with x hx hw hv
    apply PiLp.ext
    intro i
    change (wkpGradientCLM (W : WkpSpaceOn n 1 2 Ω) x) i =
      Real.exp (-b x)*((wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x) i-
        baseCoordCLM V x*(gradient b x) i)
    rw [hw i]
    change wkpCoordinateCLM (singleDerivIndex n i) (W : WkpSpaceOn n 1 2 Ω) x = _
    rw [hx i,hPartial i]
    have hVi : wkpCoordinateCLM (singleDerivIndex n i) (V : WkpSpaceOn n 1 2 Ω) x =
        (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x) i := (hv i).symm
    rw [hVi,PDE.gradient_apply_eq_partialDeriv]
    change -Real.exp (-b x)*PDE.partialDeriv i b x*baseCoordCLM V x+
      Real.exp (-b x)*(wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x) i = _
    ring
  · intro B hB
    filter_upwards [hBase,hB] with x hx hz
    intro hnot
    change baseCoordCLM W x = a x*baseCoordCLM V x at hx
    rw [hx,hz hnot,mul_zero]

end WeightedCalderon.CriticalRegularity
