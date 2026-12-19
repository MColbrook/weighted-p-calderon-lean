module
public import FullPaperCoupledGlobalJetReadout
public import FullPaperH01SourceBridge
public import FullPaperMatrixSourceBridge
/-! Genuine weighted-gradient meaning of a transported full-pair H1 reading.
The input is the native field equality for the SAME global readout; no scalar
gradient is integrated and no inverse or state is reselected. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P Q : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem coupledGlobalJetReadout_weighted_reading
    (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (p : ℝ) (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (W : Set (Space (m+1))) (L : Q→Space (m+1)→Space (m+1))
    (hField : ∀ u,(fun x => tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (G (e.symm u)) x))=ᵐ[volume.restrict W] L u) :
    ∀ u,(fun x => linearizedSqrtAction p (γ x) (a x)
      (h1Gradient ⟨coupledGlobalJetReadout e G u,
        coupledGlobalJetReadout_isHkJet e G u⟩ x))=ᵐ[volume.restrict W] L u := by
  intro u
  let U : Hk (m+1) 1 (univ : Set (Space (m+1))) :=
    ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
  have hNative : toNativeHk U=G (e.symm u) :=
    coupledGlobalJetReadout_toNative e G u
  have hGradient : h1Gradient U=ᵐ[volume.restrict W]
      (wkpGradientCLM (G (e.symm u)) : Space (m+1)→Space (m+1)) := by
    simpa only [hNative] using!
      (ae_restrict_of_ae_restrict_of_subset (subset_univ W)
        (h1Gradient_eq_native_ae U))
  filter_upwards [hGradient,hField u] with x hx hf
  rw [linearizedSqrtAction_eq_source,←tensorSqrt_apply]
  change tensorSqrt p (γ x) (a x) (h1Gradient U x)=L u x
  rw [hx]
  exact hf
end PalomarPaper
