module
public import LinearPlaneFirstJets
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Actual ALL finite spatial jets of true linear plane waves, with polynomial
frequency growth. Higher linear-phase derivatives vanish by genuine Frechet
calculus. The attributed pinned oscillatory derivative bound is reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN CalderonPaper
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem linearPlaneWave_finite_jet_bound (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ ξ y : E,∀ j≤N,
      ‖iteratedFDeriv ℝ j (fun z : E => Complex.exp (Complex.I*(⟪ξ,z⟫_ℝ : ℂ))) y‖
        ≤C*(1+‖ξ‖)^N := by
  refine ⟨(N.factorial:ℝ)*oscillatoryPhaseJetBound,mul_nonneg (by positivity) oscillatoryPhaseJetBound_nonneg,?_⟩
  intro ξ y j hj
  let φ : E → ℝ := innerSL ℝ ξ
  have hφ : ContDiff ℝ ∞ φ := (innerSL ℝ ξ).contDiff
  have hi (i : ℕ) (hi1 : 1 ≤ i) (_hiN : i ≤ N) :
      ‖iteratedFDeriv ℝ i φ y‖≤1+‖ξ‖ := by
    rcases i with _|i
    · omega
    rcases i with _|i
    · rw [norm_iteratedFDeriv_one]
      simpa only [φ,ContinuousLinearMap.fderiv,innerSL_apply_norm] using
        (le_add_of_nonneg_left zero_le_one : ‖ξ‖≤1+‖ξ‖)
    · have he : fderiv ℝ φ=fun _ => innerSL ℝ ξ := funext (fun x =>
        (innerSL ℝ ξ).fderiv)
      calc
        _ = ‖iteratedFDeriv ℝ (i+1) (fderiv ℝ φ) y‖ :=
          (norm_iteratedFDeriv_fderiv (n := i+1)).symm
        _ = 0 := by
          rw [he,iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,norm_zero]
        _ ≤ 1+‖ξ‖ := by positivity
  have H := norm_iteratedFDeriv_oscillatoryPhase_le (phase := φ) hφ.contDiffAt
    (le_add_of_nonneg_right (norm_nonneg ξ) : 1≤1+‖ξ‖) N hi
      zero_lt_one le_rfl j hj
  simpa only [inv_one,one_pow,mul_one,div_one,φ,innerSL_apply_apply] using H

end WeightedCalderon.GreenSource
