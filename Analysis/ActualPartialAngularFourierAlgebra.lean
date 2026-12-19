module
public import ActualPartialAngularFourierCompactFamily
/-! Actual transverse Fourier linearity and second derivative symbols
on the genuine smooth compact families. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap LineDeriv ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

theorem actualPartialAngularFourier_add
    (f g : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (p : P) (ξ : T) :
    actualPartialAngularFourier (fun q => f q+g q) p ξ =
      actualPartialAngularFourier f p ξ+actualPartialAngularFourier g p ξ := by
  let S : 𝓢(T,ℂ) := (actual_transverse_slice_hasCompactSupport f hc p).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id))
  let R : 𝓢(T,ℂ) := (actual_transverse_slice_hasCompactSupport g hd p).toSchwartzMap
    (hg.comp (contDiff_const.prodMk contDiff_id))
  change actualAngularFourier (S+R : 𝓢(T,ℂ)) ξ =
    actualAngularFourier S ξ+actualAngularFourier R ξ
  have h := congrArg (fun g : 𝓢(T,ℂ) => g ((2*Real.pi)⁻¹ • ξ))
    (FourierTransform.fourier_add S R)
  simpa only [actualAngularFourier,←SchwartzMap.fourier_coe,SchwartzMap.add_apply] using h

theorem actualPartialAngularFourier_smul (f : P × T → ℂ) (c : P → ℂ)
    (p : P) (ξ : T) :
    actualPartialAngularFourier (fun q => c q.1*f q) p ξ =
      c p*actualPartialAngularFourier f p ξ := by
  unfold actualPartialAngularFourier
  rw [actualAngularFourier_eq_integral,actualAngularFourier_eq_integral]
  simp_rw [mul_left_comm _ (c p)]
  exact integral_const_mul (c p) _

theorem actualPartialAngularFourier_sum {κ : Type} (s : Finset κ)
    (F : κ → P × T → ℂ)
    (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (hcF : ∀ j ∈ s, HasCompactSupport (F j)) (p : P) (ξ : T) :
    actualPartialAngularFourier (fun q => ∑ j ∈ s, F j q) p ξ =
      ∑ j ∈ s, actualPartialAngularFourier (F j) p ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold actualPartialAngularFourier
      rw [actualAngularFourier_eq_integral]
      simp
  | @insert j s hjs ih =>
      have hs : ContDiff ℝ ∞ (fun q => ∑ k ∈ s, F k q) :=
        ContDiff.sum fun k hk => hF k (Finset.mem_insert_of_mem hk)
      have hcs : HasCompactSupport (fun q => ∑ k ∈ s, F k q) := by
        convert (HasCompactSupport.finset_sum fun k hk =>
          hcF k (Finset.mem_insert_of_mem hk)) using 1
        funext q
        simp only [Finset.sum_apply]
      simp only [Finset.sum_insert hjs]
      rw [actualPartialAngularFourier_add (F j) _ (hF j (Finset.mem_insert_self _ _))
        (hcF j (Finset.mem_insert_self _ _)) hs hcs]
      rw [ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
        (fun k hk => hcF k (Finset.mem_insert_of_mem hk))]

theorem actualPartialAngularFourier_transverse_second
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : P) (v w ξ : T) :
    actualPartialAngularFourier
      (fun q => fderiv ℝ (fun r => fderiv ℝ f r (0,v)) q (0,w)) p ξ =
      (-Complex.ofReal (inner ℝ ξ w*inner ℝ ξ v))*actualPartialAngularFourier f p ξ := by
  let df : P × T → ℂ := fun q => fderiv ℝ f q (0,v)
  have hdf : ContDiff ℝ ∞ df :=
    (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have hcdf : HasCompactSupport df := hc.fderiv_apply ℝ (0,v)
  rw [actualPartialAngularFourier_transverse_lineDeriv df hdf hcdf p w ξ]
  rw [actualPartialAngularFourier_transverse_lineDeriv f hf hc p v ξ]
  push_cast
  rw [←mul_assoc,←mul_assoc]
  ring_nf
  simp only [Complex.I_sq]
  ring

end WeightedCalderon.TransverseFourier
end
