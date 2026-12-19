module
public import ActualPartialAngularFourierCompactFamily
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Actual commutation of the transverse Fourier integral with remaining-variable
derivatives. Compact support supplies every integrability and derivative bound.
No parameter-derivative or transform-intertwining certificate is assumed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap LineDeriv ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

theorem actualPartialAngularFourier_parameter_lineDeriv
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p v : P) (ξ : T) :
    fderiv ℝ (fun q => actualPartialAngularFourier f q ξ) p v =
      actualPartialAngularFourier (fun q => fderiv ℝ f q (v,0)) p ξ := by
  let G : P × T → ℂ := fun q =>
    Complex.exp (Complex.ofReal (-inner ℝ q.2 ξ)*Complex.I)*f q
  have hG : ContDiff ℝ ∞ G := by
    dsimp only [G]
    have hco : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hi : ContDiff ℝ ∞ (fun q : P × T => inner ℝ q.2 ξ) :=
      contDiff_snd.inner ℝ contDiff_const
    fun_prop
  have hcG : HasCompactSupport G := hc.mul_left
  let J : P →L[ℝ] P × T := (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] T)
  let D : T → P →L[ℝ] ℂ := fun z => (fderiv ℝ G (p,z)).comp J
  have hD : Continuous D :=
    (((contDiff_infty_iff_fderiv.mp hG).2.comp
      (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const).continuous
  have hcD : HasCompactSupport D := by
    apply HasCompactSupport.intro (hcG.image continuous_snd)
    intro z hz
    have hnot : (p,z) ∉ tsupport G := by
      intro hp
      exact hz ⟨(p,z),hp,rfl⟩
    simp only [D,fderiv_of_notMem_tsupport ℝ hnot,ContinuousLinearMap.zero_comp]
  have hDi : Integrable D := hD.integrable_of_hasCompactSupport hcD
  have hSupp : ∀ q z, z ∉ Prod.snd '' tsupport G → G (q,z) = 0 := by
    intro q z hz
    by_contra hn
    exact hz ⟨(q,z),subset_tsupport G hn,rfl⟩
  have hInt := CompactParametricIntegral.actual_hasFDerivAt_integral_of_uniform_compact_support
    (Prod.snd '' tsupport G) (hcG.image continuous_snd) G hG hSupp p
  have heq : (fun q => ∫ z, G (q,z)) =
      (fun q => actualPartialAngularFourier f q ξ) := by
    funext q
    exact (actualAngularFourier_eq_integral (fun z => f (q,z)) ξ).symm
  change HasFDerivAt (fun q => ∫ z, G (q,z)) (∫ z, D z) p at hInt
  rw [heq] at hInt
  rw [hInt.fderiv,ContinuousLinearMap.integral_apply hDi]
  unfold actualPartialAngularFourier
  rw [actualAngularFourier_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hp : HasFDerivAt (fun q : P => (q,z)) J p :=
      (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) z p)
    have hGF := (hG.differentiable (by simp) (p,z)).hasFDerivAt.comp p hp
    have hF := (hf.differentiable (by simp) (p,z)).hasFDerivAt.comp p hp
    have hright := hF.const_smul
      (Complex.exp (Complex.ofReal (-inner ℝ z ξ)*Complex.I))
    have hDeq : D z =
        Complex.exp (Complex.ofReal (-inner ℝ z ξ)*Complex.I) •
          (fderiv ℝ f (p,z)).comp J := hGF.unique hright
    dsimp only
    rw [hDeq]
    rfl

theorem actualPartialAngularFourier_parameter_second
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p v w : P) (ξ : T) :
    fderiv ℝ (fun q => fderiv ℝ
      (fun r => actualPartialAngularFourier f r ξ) q v) p w =
      actualPartialAngularFourier
        (fun q => fderiv ℝ (fun r => fderiv ℝ f r (v,0)) q (w,0)) p ξ := by
  let df : P × T → ℂ := fun q => fderiv ℝ f q (v,0)
  have hdf : ContDiff ℝ ∞ df :=
    (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have hcdf : HasCompactSupport df := hc.fderiv_apply ℝ (v,0)
  have heq : (fun q => fderiv ℝ (fun r => actualPartialAngularFourier f r ξ) q v) =
      (fun q => actualPartialAngularFourier df q ξ) :=
    funext fun q => actualPartialAngularFourier_parameter_lineDeriv f hf hc q v ξ
  rw [heq]
  exact actualPartialAngularFourier_parameter_lineDeriv df hdf hcdf p w ξ

end WeightedCalderon.TransverseFourier
end
