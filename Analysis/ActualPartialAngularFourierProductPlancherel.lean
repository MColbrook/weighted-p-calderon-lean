module
public import ActualPartialAngularFourierCompactFamily
public import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine product Plancherel for the transverse angular transform,
with every Fubini integrability assertion derived from smooth compact
support. The (2*pi)^d factor is retained exactly. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "P" => EuclideanSpace ℝ κ
local notation "T" => EuclideanSpace ℝ ι

theorem actualAngularFourier_norm_sq_integrable (f : 𝓢(T,ℂ)) :
    Integrable (fun ξ => ‖actualAngularFourier f ξ‖^2) := by
  have h : Integrable (fun ξ : T => ‖(𝓕 f) ξ‖^2) :=
    ((𝓕 f).memLp 2).integrable_norm_pow (by norm_num)
  have hs := h.comp_smul (by positivity : (2*Real.pi)⁻¹ ≠ 0)
  simpa only [actualAngularFourier,←SchwartzMap.fourier_coe] using hs

theorem actualPartialAngularFourier_norm_sq_integrable_slice
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : P) :
    Integrable (fun ξ => ‖actualPartialAngularFourier f p ξ‖^2) := by
  let S : 𝓢(T,ℂ) := (actual_transverse_slice_hasCompactSupport f hc p).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id))
  exact actualAngularFourier_norm_sq_integrable S

theorem actualPartialAngularFourier_norm_sq_integrable_product
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun q : P × T => ‖actualPartialAngularFourier f q.1 q.2‖^2)
      ((volume : Measure P).prod (volume : Measure T)) := by
  have hnc : HasCompactSupport (fun q : P × T => ‖f q‖^2) := by
    simpa only [Function.comp_def] using
      (hc.comp_left (g := fun z : ℂ => ‖z‖^2) (by simp))
  have hnC : Continuous (fun q : P × T => ‖f q‖^2) := by fun_prop
  have hi : Integrable (fun q : P × T => ‖f q‖^2) :=
    hnC.integrable_of_hasCompactSupport hnc
  have hm : AEStronglyMeasurable
      (fun q : P × T => ‖actualPartialAngularFourier f q.1 q.2‖^2)
      ((volume : Measure P).prod (volume : Measure T)) :=
    ((actualPartialAngularFourier_contDiff f hf hc).continuous.norm.pow 2).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall
    (actualPartialAngularFourier_norm_sq_integrable_slice f hf hc),?_⟩
  have h := hi.integral_prod_left.const_mul ((2*Real.pi)^(Fintype.card ι))
  convert h using 1
  funext p
  simp only [Real.norm_eq_abs,abs_pow,abs_norm]
  exact actualPartialAngularFourier_plancherel_slice f hf hc p

theorem actualPartialAngularFourier_plancherel_product
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ ξ, ∫ p, ‖actualPartialAngularFourier f p ξ‖^2) =
      (2*Real.pi)^(Fintype.card ι)*(∫ q : P × T, ‖f q‖^2) := by
  have hnc : HasCompactSupport (fun q : P × T => ‖f q‖^2) := by
    simpa only [Function.comp_def] using
      (hc.comp_left (g := fun z : ℂ => ‖z‖^2) (by simp))
  have hnC : Continuous (fun q : P × T => ‖f q‖^2) := by fun_prop
  have hi : Integrable (fun q : P × T => ‖f q‖^2) :=
    hnC.integrable_of_hasCompactSupport hnc
  have hF := actualPartialAngularFourier_norm_sq_integrable_product f hf hc
  calc
    _ = ∫ p, ∫ ξ, ‖actualPartialAngularFourier f p ξ‖^2 :=
      (integral_integral_swap hF).symm
    _ = ∫ p, (2*Real.pi)^(Fintype.card ι)*(∫ z, ‖f (p,z)‖^2) :=
      integral_congr_ae (Eventually.of_forall
        (actualPartialAngularFourier_plancherel_slice f hf hc))
    _ = (2*Real.pi)^(Fintype.card ι)*(∫ p, ∫ z, ‖f (p,z)‖^2) :=
      integral_const_mul _ _
    _ = _ := congrArg (fun a : ℝ => (2*Real.pi)^(Fintype.card ι)*a)
      (integral_integral hi)

end WeightedCalderon.TransverseFourier
end
