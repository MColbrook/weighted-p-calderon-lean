module
public import PhysicalPlaneDephase
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual linear plane waves have polynomial first spatial jets, uniformly
in the frequency on the entire native space. This supplies the true H1
Fourier-lift bound without an exterior growing transport wave. The pinned
OscillatoryPhaseJets kernel proof is reused with its retained attribution;
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem planePhase_identity_eq_inner {n : ℕ} (ξ y : X n) :
    ParametricLayerCoefficients.planePhase (fun ν : X n => ν) (ξ,y)=⟪ξ,y⟫_ℝ := by
  simp [ParametricLayerCoefficients.planePhase,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

theorem linearPlaneWave_first_jet_bound :
    ∃ C : ℝ,0≤C ∧ ∀ ξ y : E,∀ j≤1,
      ‖iteratedFDeriv ℝ j (fun z : E => Complex.exp (Complex.I*(⟪ξ,z⟫_ℝ : ℂ))) y‖≤C*(1+‖ξ‖) := by
  refine ⟨oscillatoryPhaseJetBound,oscillatoryPhaseJetBound_nonneg,?_⟩
  intro ξ y j hj
  let φ : E → ℝ := innerSL ℝ ξ
  have hφ : ContDiff ℝ ∞ φ := (innerSL ℝ ξ).contDiff
  have hi (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 1) : ‖iteratedFDeriv ℝ i φ y‖≤1+‖ξ‖ := by
    have heq : i=1 := by omega
    subst i
    rw [norm_iteratedFDeriv_one]
    simpa only [φ,ContinuousLinearMap.fderiv,innerSL_apply_norm] using
      (le_add_of_nonneg_left zero_le_one : ‖ξ‖≤1+‖ξ‖)
  have H := norm_iteratedFDeriv_oscillatoryPhase_le (phase := φ) hφ.contDiffAt
    (le_add_of_nonneg_right (norm_nonneg ξ) : 1≤1+‖ξ‖) 1 hi
      zero_lt_one le_rfl j hj
  simpa only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one,inv_one,mul_one,div_one,φ,
    innerSL_apply_apply] using H

end WeightedCalderon.GreenSource
