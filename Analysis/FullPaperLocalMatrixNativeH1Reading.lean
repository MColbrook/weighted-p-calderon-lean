module
public import FullPaperH01SourceBridge
public import production_contract_full.WeightedGreenSourceStatements
/-! A true native H1 reading transfers the actual local matrix weak law to
the SAME pure weak-gradient jet, without any pointwise Sobolev evaluation. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem local_matrix_equation_of_native_H1_reading
    (U : Hk n 1 (univ : Set (Space n)))
    (P : HkSpaceOn n 1 (univ : Set (Space n))) (hP : toNativeHk U=P)
    (V : Opens (Space n)) (C : MatrixField n) (F : Space n→ℝ)
    (hLocal : ∀ φ : SmoothTest V,
      Integrable (matrixPairDensity C (wkpGradientCLM P) (gradient φ.toFun)) (domainMeasure V) ∧
      Integrable (fun x => F x*φ x) (domainMeasure V) ∧
      (∫ x,matrixPairDensity C (wkpGradientCLM P) (gradient φ.toFun) x ∂domainMeasure V)=
        ∫ x,F x*φ x ∂domainMeasure V) :
    ∀ φ : SmoothTest V,
      Integrable (matrixPairDensity C (h1Gradient U) (gradient φ.toFun)) (domainMeasure V) ∧
      Integrable (fun x => F x*φ x) (domainMeasure V) ∧
      (∫ x,matrixPairDensity C (h1Gradient U) (gradient φ.toFun) x ∂domainMeasure V)=
        ∫ x,F x*φ x ∂domainMeasure V := by
  have hGrad : h1Gradient U=ᵐ[domainMeasure V] (wkpGradientCLM P : Space n→Space n) := by
    simpa only [hP] using!
      (ae_restrict_of_ae_restrict_of_subset (subset_univ (V : Set (Space n)))
        (h1Gradient_eq_native_ae U))
  intro φ
  have hAE : matrixPairDensity C (wkpGradientCLM P) (gradient φ.toFun)
      =ᵐ[domainMeasure V] matrixPairDensity C (h1Gradient U) (gradient φ.toFun) := by
    filter_upwards [hGrad] with x hx
    simp only [matrixPairDensity,hx]
  obtain ⟨hi,hl,he⟩ := hLocal φ
  exact ⟨hi.congr hAE,hl,(integral_congr_ae hAE).symm.trans he⟩
end PalomarPaper
