module
public import FullPaperCoupledGlobalJetReadout
/-! Every actual rough L2 load acts continuously on the SAME bounded full-pair
H1 reading, with its literal integral against every full-pair test. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P Q : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem exists_coupled_global_jet_integral_load (e : P ≃ₗᵢ[ℝ] Q)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W : Opens (Space (m+1))) (F : Lp ℝ 2 (domainMeasure W)) :
    ∃ ell : StrongDual ℝ Q,∀ test,
      Integrable (fun x => F x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
        (domainMeasure W) ∧
      ell test=∫ x,F x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
        ∂domainMeasure W := by
  let ellN := (innerSL ℝ F).comp (coupledWindowBaseReadout W G)
  let ell := ellN.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨ell,?_⟩
  intro test
  have hRow := coupledGlobalJetReadout_base_restrict_ae e G W test
  have hInt := L2.integrable_inner (𝕜 := ℝ) F
    (coupledWindowBaseReadout W G (e.symm test))
  have hAE :
      (fun x => ⟪F x,coupledWindowBaseReadout W G (e.symm test) x⟫_ℝ)
      =ᵐ[domainMeasure W] fun x => F x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x := by
    filter_upwards [hRow] with x hx
    simp [hx,RCLike.inner_apply,mul_comm]
  refine ⟨hInt.congr hAE,?_⟩
  change ⟪F,coupledWindowBaseReadout W G (e.symm test)⟫_ℝ=_
  rw [L2.inner_def]
  exact integral_congr_ae hAE
end PalomarPaper
