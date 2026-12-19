module

public import ProjectedAffineNormalValuePower

/-! Genuine affine normal-value power and interior derivative Holder control
give actual tangential gradient convergence to the OWN projected datum.
The constructed normal slope cancels in every direction fixed by the projection
and killed by the actual normal functional. Codex AI.
No unknown gradient convergence or tangent PDE is assumed. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_projected_normal_tangent_gradient_power_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (P : E →L[ℝ] E) (ν : E →L[ℝ] ℝ)
    (Ch Cv Cscale : ℝ) (hCh : 0 ≤ Ch) (hCv : 0 ≤ Cv) (hCscale : 0 < Cscale)
    (a b : ℝ≥0) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ (γ : ℝ≥0) (K : ℝ), 0 < γ ∧ γ < 1 ∧ 0 ≤ K ∧
      ∀ (u : E → ℝ) (d : ℝ) (x : E) (t R amp : ℝ)
        (ht : 0 < t) (_htR : t ≤ R) (hamp : 0 < amp),
      Cscale*R ≤ amp →
      (∀ y ∈ ball x t, DifferentiableAt ℝ u y) →
      HolderOnWith ⟨Ch*amp/t^(a : ℝ),by positivity⟩ a (fderiv ℝ u) (ball x t) →
      (∀ y ∈ ball x t, ‖u y-f (P y)-d*ν y‖ ≤ Cv*amp*t*(t/R)^(b : ℝ)) →
      (‖fderiv ℝ u x-(((fderiv ℝ f (P x)).comp P)+d • ν)‖ ≤
        K*amp*(t/R)^(γ : ℝ)) ∧
      ∀ e : E, P e = e → ν e = 0 →
        ‖fderiv ℝ u x e-fderiv ℝ f (P x) e‖ ≤
          K*amp*(t/R)^(γ : ℝ)*‖e‖ := by
  obtain ⟨Cvalue,hCvalue,hValueBudget⟩ :=
    exists_uniform_projected_affine_normal_value_power_budget f hf hfc P ν
      Cv Cscale hCv hCscale b hb1.le
  obtain ⟨γ,K,hγ,hγ1,hK,hInterp⟩ :=
    exists_gradient_power_error_of_affine_value_power (E := E) Ch Cvalue hCh hCvalue a b ha ha1 hb hb1
  refine ⟨γ,K,hγ,hγ1,hK,?_⟩
  intro u d x t R amp ht htR hamp hScale hDiff hHolder hValue
  let φ : E →L[ℝ] ℝ := ((fderiv ℝ f (P x)).comp P)+d • ν
  have hGrad : ‖fderiv ℝ u x-φ‖ ≤ K*amp*(t/R)^(γ : ℝ) :=
    hInterp u φ (f (P x)+d*ν x) x t R amp ht htR hamp hDiff hHolder
      (hValueBudget u d x t R amp ht htR hamp hScale hValue)
  refine ⟨hGrad,?_⟩
  intro e hPe hνe
  have hφ : φ e = fderiv ℝ f (P x) e := by
    simp only [φ,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hPe,hνe,mul_zero,add_zero]
  calc
    _ = ‖(fderiv ℝ u x-φ) e‖ := by rw [ContinuousLinearMap.sub_apply,hφ]
    _ ≤ ‖fderiv ℝ u x-φ‖*‖e‖ := (fderiv ℝ u x-φ).le_opNorm e
    _ ≤ K*amp*(t/R)^(γ : ℝ)*‖e‖ :=
      mul_le_mul_of_nonneg_right hGrad (norm_nonneg _)

end WeightedCalderon.CriticalRegularity
