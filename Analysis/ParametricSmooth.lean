module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

/-!
# Smooth parameter dependence of definite integrals

This derives the smooth result by iterating Mathlib's kernel-proved
differentiation under the integral. Local uniform bounds come from compact
closed balls in the parameter space and the compact integration interval.
It is used for the actual cell inverse, including smooth slow parameters.

Attribution: the dominated derivative theorem is Mathlib's
`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`, in
Yury Kudryashov's ParametricIntervalIntegral (Apache-2.0).
-/

@[expose] public section

namespace WeightedCalderon.Parametric

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

noncomputable section

universe v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]

def partialFirst (F : E × ℝ → G) (z : E × ℝ) : E →L[ℝ] G :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem partialFirst_contDiff (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialFirst F) := by
  exact (hF.fderiv_right (by simp)).clm_comp contDiff_const

theorem partialFirst_hasFDerivAt (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (x : E) (t : ℝ) : HasFDerivAt (fun y => F (y, t)) (partialFirst F (x, t)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt (x := x)).add_const (0, t)
  exact ((hF.differentiable (by simp) (x, t)).hasFDerivAt.comp x hpair)

/-- Actual parameter derivative of the integral; the domination hypothesis
is obtained from smoothness on a compact local product, not assumed. -/
theorem hasFDerivAt_intervalIntegral [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in a..b, F (x, t))
      (∫ t in a..b, partialFirst F (x₀, t)) x₀ := by
  have hD : Continuous (partialFirst F) := (partialFirst_contDiff F hF).continuous
  have hK : IsCompact (Metric.closedBall x₀ (1 : ℝ) ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1))
  · exact Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx => hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ x _ => partialFirst_hasFDerivAt F hF x t

/-- A finite-order conclusion, proved uniformly for every Banach codomain
so that induction can be applied to the operator-valued partial derivative. -/
theorem contDiff_intervalIntegral_nat [ProperSpace E] (n : ℕ) :
    ∀ {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (F : E × ℝ → H), ContDiff ℝ ∞ F →
      ∀ a b : ℝ, ContDiff ℝ (n : ℕ∞ω) (fun x => ∫ t in a..b, F (x, t)) := by
  induction n with
  | zero =>
    intro H _ _ _ F hF a b
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F (x, t)) :=
      fun x => (hasFDerivAt_intervalIntegral F hF a b x).differentiableAt
    exact contDiff_zero.mpr hdiff.continuous
  | succ n ih =>
    intro H _ _ _ F hF a b
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F (x, t)) :=
      fun x => (hasFDerivAt_intervalIntegral F hF a b x).differentiableAt
    have hderiv : fderiv ℝ (fun x => ∫ t in a..b, F (x, t)) =
        fun x => ∫ t in a..b, partialFirst F (x, t) :=
      funext fun x => (hasFDerivAt_intervalIntegral F hF a b x).fderiv
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hderiv]
    exact ih (partialFirst F) (partialFirst_contDiff F hF) a b

/-- Smoothness for all finite derivative orders, with arbitrary Banach-valued
output. The order is C∞, not the stronger analytic top order. -/
theorem contDiff_intervalIntegral [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F (x, t)) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_intervalIntegral_nat n F hF a b

/-- Joint smoothness in the slow parameter and the upper endpoint. The
change of variables is exact also when the endpoint is zero or negative. -/
theorem contDiff_primitive [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : E × ℝ => ∫ t in (0 : ℝ)..z.2, F (z.1, t)) := by
  let H : (E × ℝ) × ℝ → G := fun z => F (z.1.1, z.1.2 * z.2)
  have hmap : ContDiff ℝ ∞ (fun z : (E × ℝ) × ℝ => (z.1.1, z.1.2 * z.2)) := by
    fun_prop
  have hH : ContDiff ℝ ∞ H := hF.comp hmap
  have hI := contDiff_intervalIntegral H hH 0 1
  have hscaled : ContDiff ℝ ∞ (fun z : E × ℝ => z.2 • ∫ t in (0 : ℝ)..1, H (z, t)) :=
    contDiff_snd.smul hI
  have heq : (fun z : E × ℝ => ∫ t in (0 : ℝ)..z.2, F (z.1, t)) =
      (fun z : E × ℝ => z.2 • ∫ t in (0 : ℝ)..1, H (z, t)) := by
    funext z
    symm
    simpa only [H, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => F (z.1, t)) z.2)
  rw [heq]
  exact hscaled

end

end WeightedCalderon.Parametric
