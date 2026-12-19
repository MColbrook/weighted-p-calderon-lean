module
public import FullPaperCoupledGlobalJetReadout
public import FullPaperH01SourceBridge
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
/-! Literal value and full weak-gradient compatibility of constructed global
jet readings. The native exterior graph identity yields both AE readings. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P Q : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem coupledGlobalJetReadout_exterior_reading
    (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (Ω : Opens (Space (m+1)))
    (R : Q→Hk (m+1) 1 (Ω : Set (Space (m+1))))
    (hR : ∀ u,restrictCLM Ω.isOpen.measurableSet
      (subset_univ (Ω : Set (Space (m+1)))) (G (e.symm u))=toNativeHk (R u)) :
    ∀ u,
      hkBase ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
        =ᵐ[domainMeasure Ω] hkBase (R u) ∧
      h1Gradient ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
        =ᵐ[domainMeasure Ω] h1Gradient (R u) := by
  intro u
  let U : Hk (m+1) 1 (univ : Set (Space (m+1))) :=
    ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
  have hNative : toNativeHk U=G (e.symm u) :=
    coupledGlobalJetReadout_toNative e G u
  constructor
  · have h := restrictCLM_apply_ae Ω.isOpen.measurableSet
      (subset_univ (Ω : Set (Space (m+1)))) (G (e.symm u)) (baseIndex (m+1) 1)
    rw [hR u] at h
    simpa only [hkBase_eq_native,hNative] using! h.symm
  · have hG : h1Gradient U=ᵐ[domainMeasure Ω]
        (wkpGradientCLM (G (e.symm u)) : Space (m+1)→Space (m+1)) := by
      simpa only [hNative] using!
        (ae_restrict_of_ae_restrict_of_subset
          (subset_univ (Ω : Set (Space (m+1)))) (h1Gradient_eq_native_ae U))
    have hRestrict := wkpGradientCLM_restrictCLM_ae Ω.isOpen.measurableSet
      (subset_univ (Ω : Set (Space (m+1)))) (G (e.symm u))
    rw [hR u] at hRestrict
    exact hG.trans (hRestrict.symm.trans (h1Gradient_eq_native_ae (R u)).symm)
end PalomarPaper
