module
public import FullPaperSobolevSourceBridge
public import FullPaperCoupledHilbertSourceTransport
public import PhysicalObservedFullSource
/-! Bounded genuine H1 jet readings of the SAME full-pair source.
Arbitrary rough compact-window loads retain their literal all-test integral. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P Q : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def coupledGlobalJetReadout (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1)))) :
    Q→L[ℝ]HkAmbient (m+1) 1 (univ : Set (Space (m+1))) :=
  (wkpSubmoduleOn (m+1) 1 (2 : ENNReal) (univ : Set (Space (m+1)))).subtypeL.comp
    (G.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coupledGlobalJetReadout_isHkJet (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1)))) (u : Q) :
    IsHkJet (coupledGlobalJetReadout e G u) :=
  (ofNativeHk (G (e.symm u))).property

theorem coupledGlobalJetReadout_toNative (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1)))) (u : Q) :
    toNativeHk ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩=
      G (e.symm u) := rfl

theorem coupledGlobalJetReadout_base_restrict_ae (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W : Opens (Space (m+1))) (u : Q) :
    (coupledWindowBaseReadout W G (e.symm u) : Space (m+1)→ℝ)
      =ᵐ[domainMeasure W]
        hkBase ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩ := by
  have h := restrictCLM_apply_ae W.isOpen.measurableSet
    (subset_univ (W : Set (Space (m+1)))) (G (e.symm u)) (baseIndex (m+1) 1)
  exact h

theorem transported_observed_source_weak_reading
    (e : P ≃ₗᵢ[ℝ] Q) (b : P→L[ℝ]StrongDual ℝ P)
    (S : StrongDual ℝ P→L[ℝ]P)
    (hS : ∀ ell : StrongDual ℝ P,∀ v,b (S ell) v=ell v)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W : Opens (Space (m+1))) (F : Lp ℝ 2 (domainMeasure W)) :
    let ell := (innerSL ℝ F).comp (coupledWindowBaseReadout W G);
    let state := e (S ell);
    ∀ test : Q,
      Integrable (fun x => F x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
        (domainMeasure W) ∧
      transportedPairForm e b state test=
        ∫ x,F x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
            ∂domainMeasure W := by
  dsimp only
  intro test
  let ell := (innerSL ℝ F).comp (coupledWindowBaseReadout W G)
  have hRow := coupledGlobalJetReadout_base_restrict_ae e G W test
  have hInt := L2.integrable_inner (𝕜 := ℝ) F
    (coupledWindowBaseReadout W G (e.symm test))
  have hAE :
      (fun x => ⟪F x,coupledWindowBaseReadout W G (e.symm test) x⟫_ℝ)
      =ᵐ[domainMeasure W]
        fun x => F x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x := by
    filter_upwards [hRow] with x hx
    simp [hx,RCLike.inner_apply,mul_comm]
  refine ⟨hInt.congr hAE,?_⟩
  rw [transportedPairForm_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [hS ell (e.symm test)]
  change ⟪F,coupledWindowBaseReadout W G (e.symm test)⟫_ℝ=_
  rw [L2.inner_def]
  exact integral_congr_ae hAE

end PalomarPaper
