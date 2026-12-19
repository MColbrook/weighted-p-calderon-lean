module

public import BregmanBounds
public import EllipticPdes.Analysis.LpTranslation
public import EllipticPdes.SobolevP.PLaplacian
public import Mathlib.Analysis.Convex.Integral

/-!
# Quantitative Poincare estimates for every real p>1

This generalises the actual translation/slab proof in Alejandro Soto Franco's
`EllipticPdes.Analysis.LpTranslation` and `EllipticPdes.Poincare.Slab`, pinned at
216a5e796a8296878a5fe70b9bb4cfa4d0ea6538 (Apache-2.0). The segment fundamental
theorem and compact-support Fubini argument follow those proofs. Jensen's
kernel-proved integral inequality replaces their square Cauchy--Schwarz step,
so the exponent is every real p>1, including 1<p<2. The slab constant need not
be sharp; every constant and norm in the statements is an actual real object.

Author of the generalisation: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Poincare

open MeasureTheory Set intervalIntegral Metric Filter
open scoped ENNReal Topology InnerProductSpace

/-- Jensen's inequality for the norm power on the unit interval. -/
theorem norm_intervalIntegral_rpow_le (p : ℝ) (hp : 1 < p) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ^ p ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hconv : ConvexOn ℝ univ (fun r : ℝ => ‖r‖ ^ p) := by
    have heq : (WeightedCalderon.energyDensity p p : ℝ → ℝ) = fun r => ‖r‖ ^ p := by
      funext r
      simp only [WeightedCalderon.energyDensity, div_self hp0.ne', one_mul]
    rw [← heq]
    exact WeightedCalderon.convexOn_energyDensity p p hp hp0
  have hpow : Continuous (fun r : ℝ => ‖r‖ ^ p) :=
    continuous_id.norm.rpow_const (fun _ => Or.inr hp0.le)
  have hfi : Integrable f ν := (hf.intervalIntegrable 0 1).1
  have hgi : Integrable ((fun r : ℝ => ‖r‖ ^ p) ∘ f) ν :=
    ((hpow.comp hf).intervalIntegrable 0 1).1
  have hj := hconv.map_integral_le (μ := ν) hpow.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ => mem_univ _)) hfi hgi
  simpa only [intervalIntegral.integral_of_le zero_le_one, ν] using hj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem hasDerivAt_segment (hf : ContDiff ℝ 1 f) (x h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) ((fderiv ℝ f (x + t • h)) h) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  exact hf.differentiable_one.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline

theorem continuous_segment_derivative (hf : ContDiff ℝ 1 f) (x h : E) :
    Continuous (fun t : ℝ => (fderiv ℝ f (x + t • h)) h) :=
  ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const

/-- The actual fundamental theorem along the straight segment. -/
theorem sub_translation_eq_integral (hf : ContDiff ℝ 1 f) (x h : E) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • h)) h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_segment hf x h t)
    (continuous_segment_derivative hf x h).continuousOn.intervalIntegrable]
  simp

theorem norm_rpow_sub_translation_le (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (x h : E) :
    ‖f (x + h) - f x‖ ^ p ≤
      ∫ t in (0 : ℝ)..1, ‖(fderiv ℝ f (x + t • h)) h‖ ^ p := by
  rw [sub_translation_eq_integral hf x h]
  exact norm_intervalIntegral_rpow_le p hp (continuous_segment_derivative hf x h)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem integrable_fderiv_apply_rpow (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (v : E) :
    Integrable (fun x => ‖(fderiv ℝ f x) v‖ ^ p) μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.rpow_const
      (fun _ => Or.inr hp0.le)
  · exact ((hfc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)).comp_left
      (g := fun r : ℝ => ‖r‖ ^ p) (by simp [Real.zero_rpow hp0.ne'])

omit [FiniteDimensional ℝ E] in
theorem integrable_fderiv_norm_rpow (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ p) μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (hf.continuous_fderiv one_ne_zero).norm.rpow_const (fun _ => Or.inr hp0.le)
  · exact (hfc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => ‖L‖ ^ p)
      (by simp [Real.zero_rpow hp0.ne'])

/-- Compact support makes the actual product-measure segment integral finite. -/
theorem integrable_segment_rpow (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (h : E) :
    Integrable (Function.uncurry fun (x : E) (t : ℝ) =>
      ‖(fderiv ℝ f (x + t • h)) h‖ ^ p)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hcont : Continuous (Function.uncurry fun (x : E) (t : ℝ) =>
      ‖(fderiv ℝ f (x + t • h)) h‖ ^ p) :=
    (((hf.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous
      fun z : E × ℝ => z.1 + z.2 • h)).clm_apply continuous_const).norm.rpow_const
        (fun _ => Or.inr hp0.le)
  obtain ⟨R, hR⟩ := (hfc.fderiv ℝ).isCompact.isBounded.subset_closedBall 0
  have hK : IsCompact (closedBall (0 : E) (R + ‖h‖) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, ← IntegrableOn]
  refine (hcont.locallyIntegrable.integrableOn_isCompact hK).of_forall_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Ioc) ?_
  rintro ⟨x, t⟩ ⟨⟨-, ht⟩, hxK⟩
  have hx : x + t • h ∉ tsupport (fderiv ℝ f) := fun hmem => hxK ⟨by
    have h1 : ‖x + t • h‖ ≤ R := by simpa using hR hmem
    have h2 : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    rw [mem_closedBall_zero_iff, ← add_sub_cancel_right x (t • h)]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2), Ioc_subset_Icc_self ht⟩
  simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']

/-- The actual all-p translation estimate. -/
theorem integral_rpow_sub_translation_le_fderiv_apply (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (h : E) :
    ∫ x, ‖f (x + h) - f x‖ ^ p ∂μ ≤ ∫ x, ‖(fderiv ℝ f x) h‖ ^ p ∂μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let F : E → ℝ → ℝ := fun x t => ‖(fderiv ℝ f (x + t • h)) h‖ ^ p
  have hInt := integrable_segment_rpow (μ := μ) p hp hf hfc h
  have hL : Integrable (fun x => ‖f (x + h) - f x‖ ^ p) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hf.continuous.comp (by fun_prop)).sub hf.continuous).norm.rpow_const
        (fun _ => Or.inr hp0.le)
    · exact ((hfc.comp_homeomorph (Homeomorph.addRight h)).sub hfc).comp_left
        (g := fun r : ℝ => ‖r‖ ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hR : Integrable (fun x => ∫ t in (0 : ℝ)..1, F x t) μ := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hInt.integral_prod_left
  calc
    ∫ x, ‖f (x + h) - f x‖ ^ p ∂μ ≤ ∫ x, (∫ t in (0 : ℝ)..1, F x t) ∂μ :=
      integral_mono hL hR (fun x => norm_rpow_sub_translation_le p hp hf x h)
    _ = ∫ t in (0 : ℝ)..1, (∫ x, F x t ∂μ) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact integral_integral_swap hInt
    _ = ∫ x, ‖(fderiv ℝ f x) h‖ ^ p ∂μ := by
      have htranslate (t : ℝ) : (∫ x, F x t ∂μ) = ∫ x, ‖(fderiv ℝ f x) h‖ ^ p ∂μ :=
        integral_add_right_eq_self (μ := μ) (fun x => ‖(fderiv ℝ f x) h‖ ^ p) (t • h)
      simp_rw [htranslate]
      simp

/-- Quantitative all-p Poincare in an actual slab. The constant is explicit;
no sharpness is claimed. -/
theorem integral_rpow_le_of_tsupport_subset_slab (p : ℝ) (hp : 1 < p)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {a b : ℝ}
    (hs : tsupport f ⊆ ℓ ⁻¹' Ioo a b) :
    ∫ x, ‖f x‖ ^ p ∂μ ≤ |b - a| ^ p * ∫ x, ‖(fderiv ℝ f x) v‖ ^ p ∂μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let h : E := (b - a) • v
  have hdisj : ∀ x, f (x + h) * f x = 0 := by
    intro x
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    have hx := hs (subset_tsupport f h2)
    have hxh := hs (subset_tsupport f h1)
    simp only [h, map_add, map_smul, hv, smul_eq_mul, mul_one, mem_preimage, mem_Ioo] at hx hxh
    linarith [hx.1, hxh.2]
  have hfi : Integrable (fun x => ‖f x‖ ^ p) μ :=
    Continuous.integrable_of_hasCompactSupport
      (hf.continuous.norm.rpow_const (fun _ => Or.inr hp0.le))
      (hfc.comp_left (g := fun r : ℝ => ‖r‖ ^ p) (by simp [Real.zero_rpow hp0.ne']))
  have htr := integral_rpow_sub_translation_le_fderiv_apply (μ := μ) p hp hf hfc h
  have hpoint (x : E) : ‖f x‖ ^ p ≤ ‖f (x + h) - f x‖ ^ p := by
    rcases mul_eq_zero.mp (hdisj x) with hx | hx
    · simp [hx]
    · simp only [hx, norm_zero, Real.zero_rpow hp0.ne', sub_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hli : Integrable (fun x => ‖f (x + h) - f x‖ ^ p) μ :=
    Continuous.integrable_of_hasCompactSupport
      (((hf.continuous.comp (by fun_prop)).sub hf.continuous).norm.rpow_const
        (fun _ => Or.inr hp0.le))
      (((hfc.comp_homeomorph (Homeomorph.addRight h)).sub hfc).comp_left
        (g := fun r : ℝ => ‖r‖ ^ p) (by simp [Real.zero_rpow hp0.ne']))
  have hbound := (integral_mono hfi hli hpoint).trans htr
  have heq : (fun x => ‖(fderiv ℝ f x) h‖ ^ p) =
      fun x => |b - a| ^ p * ‖(fderiv ℝ f x) v‖ ^ p := by
    funext x
    simp only [h, map_smul, norm_smul, Real.norm_eq_abs]
    exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  rw [heq, MeasureTheory.integral_const_mul] at hbound
  exact hbound

/-- Boundedness puts every test function in one fixed slab. This gives one
finite real Poincare constant for all actual compactly supported C1 functions
in the prescribed set, in every positive dimension and every real p>1. -/
theorem exists_integral_rpow_poincare_of_bounded {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure] [Nontrivial F]
    (p : ℝ) (hp : 1 < p) (Ω : Set F) (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : F → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ Ω → (∫ x, ‖f x‖ ^ p ∂ν) ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ p ∂ν := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : F)
  let v : F := ‖x₀‖⁻¹ • x₀
  have hv1 : ‖v‖ = 1 := norm_smul_inv_norm hx₀
  have hv : innerSL ℝ v v = 1 := by simp [hv1]
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  have hslab : Ω ⊆ innerSL ℝ v ⁻¹' Ioo (-R - 1) (R + 1) := by
    intro x hx
    have h := abs_real_inner_le_norm v x
    rw [hv1, one_mul] at h
    have hRx := hR x hx
    rw [mem_preimage, innerSL_apply_apply, mem_Ioo]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  refine ⟨|R + 1 - (-R - 1)| ^ p, Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
  intro f hf hfc hs
  have hineq := integral_rpow_le_of_tsupport_subset_slab (μ := ν) p hp hf hfc
    (innerSL ℝ v) hv (hs.trans hslab)
  refine hineq.trans (mul_le_mul_of_nonneg_left (integral_mono
    (integrable_fderiv_apply_rpow p hp hf hfc v)
    (integrable_fderiv_norm_rpow p hp hf hfc) (fun x => ?_))
      (Real.rpow_nonneg (abs_nonneg _) _))
  exact Real.rpow_le_rpow (norm_nonneg _)
    (by simpa only [hv1, mul_one] using (fderiv ℝ f x).le_opNorm v) hp0.le

end WeightedCalderon.Poincare

end
