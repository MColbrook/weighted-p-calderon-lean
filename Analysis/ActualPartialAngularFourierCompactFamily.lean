module
public import ActualAngularFourierNormalization
public import ActualUniformCompactParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
/-! Genuine transverse angular Fourier transform of a smooth compact family.
The remaining-variable support is retained, all slice regularity is derived,
and the transverse derivative and Plancherel identities use the actual transform.
Codex AI; pinned Schwartz/compact integration reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap LineDeriv ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

def actualPartialAngularFourier (f : P × T → ℂ) (p : P) (ξ : T) : ℂ :=
  actualAngularFourier (fun z => f (p,z)) ξ

theorem actual_transverse_slice_hasCompactSupport
    (f : P × T → ℂ) (hc : HasCompactSupport f) (p : P) :
    HasCompactSupport (fun z => f (p,z)) := by
  apply HasCompactSupport.intro (hc.image continuous_snd)
  intro z hz
  by_contra hn
  exact hz ⟨(p,z),subset_tsupport f hn,rfl⟩

theorem actualPartialAngularFourier_hasCompactSupport
    (f : P × T → ℂ) (hc : HasCompactSupport f) (ξ : T) :
    HasCompactSupport (fun p => actualPartialAngularFourier f p ξ) := by
  apply HasCompactSupport.intro (hc.image continuous_fst)
  intro p hp
  unfold actualPartialAngularFourier
  rw [actualAngularFourier_eq_integral]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun z => by
    have hz : f (p,z) = 0 := by
      by_contra hn
      exact hp ⟨(p,z),subset_tsupport f hn,rfl⟩
    simp only [hz,mul_zero,Pi.zero_apply]

theorem actualPartialAngularFourier_contDiff
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun q : P × T => actualPartialAngularFourier f q.1 q.2) := by
  let G : (P × T) × T → ℂ := fun q =>
    Complex.exp (Complex.ofReal (-inner ℝ q.2 q.1.2)*Complex.I)*f (q.1.1,q.2)
  have hG : ContDiff ℝ ∞ G := by
    dsimp only [G]
    have hco : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hi : ContDiff ℝ ∞ (fun q : (P × T) × T => inner ℝ q.2 q.1.2) :=
      contDiff_snd.inner ℝ (contDiff_snd.comp contDiff_fst)
    fun_prop
  have hSupp : ∀ p z, z ∉ Prod.snd '' tsupport f → G (p,z) = 0 := by
    intro p z hz
    have hfz : f (p.1,z) = 0 := by
      by_contra hn
      exact hz ⟨(p.1,z),subset_tsupport f hn,rfl⟩
    simp only [G,hfz,mul_zero]
  have h := CompactParametricIntegral.actual_contDiff_integral_of_uniform_compact_support
    (Prod.snd '' tsupport f) (hc.image continuous_snd) G hG hSupp
  have heq : (fun q : P × T => ∫ z, G (q,z)) =
      (fun q : P × T => actualPartialAngularFourier f q.1 q.2) := by
    funext q
    exact (actualAngularFourier_eq_integral (fun z => f (q.1,z)) q.2).symm
  rw [heq] at h
  exact h

theorem actualPartialAngularFourier_transverse_lineDeriv
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : P) (v ξ : T) :
    actualPartialAngularFourier (fun q => fderiv ℝ f q (0,v)) p ξ =
      (Complex.I*Complex.ofReal (inner ℝ ξ v))*actualPartialAngularFourier f p ξ := by
  let S : 𝓢(T,ℂ) := (actual_transverse_slice_hasCompactSupport f hc p).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id))
  have heq : (fun z => fderiv ℝ f (p,z) (0,v)) = (∂_{v} S : 𝓢(T,ℂ)) := by
    funext z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hp : HasFDerivAt (fun q : T => (p,q))
        ((0 : T →L[ℝ] P).prod (ContinuousLinearMap.id ℝ T)) z :=
      (hasFDerivAt_const (𝕜 := ℝ) p z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have h := (hf.differentiable (by simp) (p,z)).hasFDerivAt.comp z hp
    change fderiv ℝ f (p,z) (0,v) = fderiv ℝ (fun q => f (p,q)) z v
    simp only [Function.comp_def] at h
    rw [h.fderiv]
    rfl
  change actualAngularFourier (fun z => fderiv ℝ f (p,z) (0,v)) ξ =
    (Complex.I*Complex.ofReal (inner ℝ ξ v))*actualAngularFourier (fun z => f (p,z)) ξ
  rw [heq]
  exact actualAngularFourier_lineDeriv S v ξ

theorem actualPartialAngularFourier_plancherel_slice
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : P) :
    (∫ ξ, ‖actualPartialAngularFourier f p ξ‖^2) =
      (2*Real.pi)^(Fintype.card ι)*(∫ z, ‖f (p,z)‖^2) := by
  let S : 𝓢(T,ℂ) := (actual_transverse_slice_hasCompactSupport f hc p).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id))
  exact actualAngularFourier_plancherel S

end WeightedCalderon.TransverseFourier
end
