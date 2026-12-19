module

public import ParametricSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Genuine C1 parameter integrals and C1 primitives. This is the finite-order
counterpart of the existing smooth cell-integral proof: local domination is
constructed from a compact product, and continuity of the derivative integral
uses the actual compact-set parametric integral theorem. No domination,
integral derivative or regularity certificate is assumed.
Attribution: root's ParametricSmooth construction, Mathlib/Yury Kudryashov's
kernel-proved parameter differentiation and compact parametric integration.
New finite-order proof Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.Parametric
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

universe v
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem continuous_intervalIntegral_C1 [ProperSpace E]
    (F : E×ℝ→G) (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b,F (x,t)) := by
  rcases le_total a b with hab|hab
  · have hh := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x : E => fun t : ℝ => F (x,t)) hF (isCompact_Icc (a := a) (b := b))
    simpa only [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc] using hh
  · have hh := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x : E => fun t : ℝ => F (x,t)) hF (isCompact_Icc (a := b) (b := a))
    have hneg : Continuous (fun x => -(∫ t in Icc b a,F (x,t))) := hh.neg
    simpa only [intervalIntegral.integral_of_ge hab,←integral_Icc_eq_integral_Ioc] using hneg

theorem hasFDerivAt_intervalIntegral_C1 [ProperSpace E] [CompleteSpace G]
    (F : E×ℝ→G) (hF : ContDiff ℝ 1 F) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in a..b,F (x,t))
      (∫ t in a..b,partialFirst F (x₀,t)) x₀ := by
  have hD : Continuous (partialFirst F) :=
    (hF.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hK : IsCompact (Metric.closedBall x₀ (1 : ℝ) ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ (by norm_num : (0 : ℝ)<1))
  · exact Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx => hC (x,t) ⟨hx,uIoc_subset_uIcc ht⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ x _ => by
      have hpair : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
        simpa using ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt (x := x)).add_const (0,t)
      exact (hF.differentiable_one (x,t)).hasFDerivAt.comp x hpair

theorem contDiff_one_intervalIntegral [ProperSpace E] [CompleteSpace G]
    (F : E×ℝ→G) (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    ContDiff ℝ 1 (fun x => ∫ t in a..b,F (x,t)) := by
  have hdiff : Differentiable ℝ (fun x => ∫ t in a..b,F (x,t)) :=
    fun x => (hasFDerivAt_intervalIntegral_C1 F hF a b x).differentiableAt
  have hderiv : fderiv ℝ (fun x => ∫ t in a..b,F (x,t))=
      fun x => ∫ t in a..b,partialFirst F (x,t) :=
    funext fun x => (hasFDerivAt_intervalIntegral_C1 F hF a b x).fderiv
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff,?_⟩
  rw [hderiv]
  exact continuous_intervalIntegral_C1 (partialFirst F)
    ((hF.continuous_fderiv (by norm_num)).clm_comp continuous_const) a b

theorem contDiff_one_primitive [ProperSpace E] [CompleteSpace G]
    (F : E×ℝ→G) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun z : E×ℝ => ∫ t in (0 : ℝ)..z.2,F (z.1,t)) := by
  let H : (E×ℝ)×ℝ→G := fun z => F (z.1.1,z.1.2*z.2)
  have hH : ContDiff ℝ 1 H := hF.comp (by fun_prop)
  have hI := contDiff_one_intervalIntegral H hH 0 1
  have hscaled : ContDiff ℝ 1
      (fun z : E×ℝ => z.2 • ∫ t in (0 : ℝ)..1,H (z,t)) :=
    contDiff_snd.smul hI
  have heq : (fun z : E×ℝ => ∫ t in (0 : ℝ)..z.2,F (z.1,t))=
      (fun z : E×ℝ => z.2 • ∫ t in (0 : ℝ)..1,H (z,t)) := by
    funext z
    symm
    simpa only [H,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => F (z.1,t)) z.2)
  rw [heq]
  exact hscaled

end WeightedCalderon.Parametric
