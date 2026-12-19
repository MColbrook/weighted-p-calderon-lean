module
public import PhysicalTrialGreenPairing
public import MatrixBoundaryFormCoercivityIndependence

/-! Actual measured DN energy compared with the nonhomogeneous Green
pairing. The genuine unshifted source operator chooses its constant
before every trial, forcing/value cap, profile order and wavelength.
After multiplication by h, true forcing order M-1 and the true bounded
L2 trial value yield error order M. Every valid coercivity witness gives
the SAME DN map by actual weak uniqueness. No energy-asymptotic or
solver certificate is an input. New Codex AI;
attributed matrix source/trace and Mathlib Hilbert norm foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_physicalComplexMatrixDN_scaled_Green_error
    (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A) :
    ∃ S : ℝ,0 ≤ S ∧
      ∀ (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) (CF CB : ℝ),0 ≤ CF → 0 ≤ CB →
        ∀ (M : ℕ),0 < M → ∀ (h : ℝ),0 < h → h ≤ 1 →
        ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
            (physicalComplexTrialComponent φ Complex.reCLM)‖ ≤ CF*h^(M-1) →
        ‖matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
            (physicalComplexTrialComponent φ Complex.imCLM)‖ ≤ CF*h^(M-1) →
        ‖wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))‖ ≤ CB →
        ‖wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))‖ ≤ CB →
        ∀ {β : ℝ} (hEll : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β),
        |h*physicalComplexMatrixDN D A hA hEll φ-h*physicalComplexMatrixGreen D A hA φ| ≤
          (S*CF^2+2*CF*CB)*h^M := by
  obtain ⟨α,hα,S,hS,hEst⟩ := exists_physicalComplexMatrixDN_scaled_trial_error D A hA
  refine ⟨S,hS,?_⟩
  intro φ CF CB hCF hCB M hM h hh hh1 hr hs hbr hbs β hβ
  let r := physicalComplexTrialComponent φ Complex.reCLM
  let s := physicalComplexTrialComponent φ Complex.imCLM
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
  let b (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) := wkpBaseCoordinateCLM (compactBoundaryLift D ψ)
  let w : ℝ := h^(M-1)
  have hw0 : 0 ≤ w := pow_nonneg hh.le _
  have hw1 : w ≤ 1 := pow_le_one₀ hh.le hh1
  have hforce (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (hf : ‖F ψ‖ ≤ CF*w) (hb : ‖b ψ‖ ≤ CB) :
      |⟪F ψ,b ψ⟫_ℝ| ≤ CF*w*CB := by
    calc
      _ = ‖⟪F ψ,b ψ⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F ψ‖*‖b ψ‖ := norm_inner_le_norm _ _
      _ ≤ (CF*w)*CB := mul_le_mul hf hb (norm_nonneg _) (mul_nonneg hCF hw0)
  have hl : |⟪F r,b r⟫_ℝ+⟪F s,b s⟫_ℝ| ≤ 2*CF*CB*w := by
    calc
      _ ≤ |⟪F r,b r⟫_ℝ|+|⟪F s,b s⟫_ℝ| := abs_add_le _ _
      _ ≤ CF*w*CB+CF*w*CB := add_le_add (hforce r hr hbr) (hforce s hs hbs)
      _ = _ := by ring
  have hd : |physicalComplexMatrixDN D A hA hβ φ-physicalComplexMatrixLiftEnergy D A hA φ| ≤
      S*CF^2*h^(2*(M-1)) := by
    rw [physicalComplexMatrixDN_independent_coercivity D A hA hβ hα φ]
    exact hEst φ CF hCF M h hh hr hs
  have hgreen : physicalComplexMatrixGreen D A hA φ=
      physicalComplexMatrixLiftEnergy D A hA φ-(⟪F r,b r⟫_ℝ+⟪F s,b s⟫_ℝ) :=
    physicalComplexMatrixGreen_eq_liftEnergy_sub_load D A hA φ
  have hb : |physicalComplexMatrixDN D A hA hβ φ-physicalComplexMatrixGreen D A hA φ| ≤
      S*CF^2*h^(2*(M-1))+2*CF*CB*w := by
    rw [hgreen]
    calc
      _ = |(physicalComplexMatrixDN D A hA hβ φ-physicalComplexMatrixLiftEnergy D A hA φ)+
          (⟪F r,b r⟫_ℝ+⟪F s,b s⟫_ℝ)| := congrArg abs (by ring)
      _ ≤ |physicalComplexMatrixDN D A hA hβ φ-physicalComplexMatrixLiftEnergy D A hA φ|+
          |⟪F r,b r⟫_ℝ+⟪F s,b s⟫_ℝ| := abs_add_le _ _
      _ ≤ _ := add_le_add hd hl
  have hp : h*w=h^M := by
    dsimp only [w]
    rw [←pow_succ']
    congr 1
    omega
  have hp2 : h*h^(2*(M-1)) ≤ h^M := by
    have hsquare : w^2 ≤ w := by nlinarith
    have hexp : h^(2*(M-1))=w^2 := by
      dsimp only [w]
      rw [Nat.mul_comm 2 (M-1),pow_mul]
    rw [hexp,←hp]
    exact mul_le_mul_of_nonneg_left hsquare hh.le
  calc
    _ = h*|physicalComplexMatrixDN D A hA hβ φ-physicalComplexMatrixGreen D A hA φ| := by
      rw [←mul_sub,abs_mul,abs_of_pos hh]
    _ ≤ h*(S*CF^2*h^(2*(M-1))+2*CF*CB*w) := mul_le_mul_of_nonneg_left hb hh.le
    _ = S*CF^2*(h*h^(2*(M-1)))+2*CF*CB*(h*w) := by ring
    _ ≤ S*CF^2*h^M+2*CF*CB*h^M := by
      rw [hp]
      exact add_le_add (mul_le_mul_of_nonneg_left hp2 (mul_nonneg hS (sq_nonneg CF))) le_rfl
    _ = _ := by ring

end WeightedCalderon.GreenSource
