module
public import production_contract_full.WeightedSourceVocabulary
public import FullPaperMatrixSourceBridge
public import FullPaperRawH01SourceBridge
public import LinearizedMetricOperator
public import LinearizedWeakForm
/-! Literal full weak-form interoperability on ANY open set.
Every raw zero-trace H1 test is realized in the genuine H01 graph.
The DJ matrix, actual Frechet gradient divergence, all rough tests
and value/gradient AE readouts are retained. Codex AI;
Mathlib/PDEAtlas weak graphs and attributed tensor identities reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrixPairDensity_linearized_eq_flux {n : ℕ} (p : ℝ)
    (gamma : Space n → ℝ) (a g h : Space n → Space n) (x : Space n) :
    matrixPairDensity (linearizedConductivity p gamma a) g h x =
      ⟪WeightedCalderon.fluxDerivative p (gamma x) (a x) (g x),h x⟫_ℝ := by
  exact WeightedCalderon.LinearizedLocal.matrix_bilinear _ _ _

theorem matrixOperator_linearized_eq_divergence {n : ℕ} (p : ℝ)
    (gamma : Space n → ℝ) (a : Space n → Space n)
    (f : Space n → ℝ) (x : Space n) :
    matrixOperator (linearizedConductivity p gamma a) f x =
      ∑ i : Fin n,PDE.partialDeriv i
        (fun y => WeightedCalderon.fluxDerivative p (gamma y) (a y)
          (gradient f y) i) x := by
  exact WeightedCalderon.ConductivityMetric.conductivityDivergence_linearized
    p gamma a f x

theorem isMatrixWeakSolution_linearized_iff_native {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (gamma : Space n → ℝ) (a : Space n → Space n) (f : Space n → ℝ)
    (F : DerivLp n 2 (Omega : Set (Space n)))
    (hF : (F : Space n → ℝ) =ᵐ[domainMeasure Omega] f)
    (U : H01 Omega) :
    IsMatrixWeakSolution Omega (linearizedConductivity p gamma a)
      f (h01Base U) (h01Gradient U) ↔
    ∀ W : H¹₀((Omega : Set (Space n))),
      Integrable (fun x =>
        ⟪WeightedCalderon.fluxDerivative p (gamma x) (a x)
          (wkpGradientCLM (toNativeH01 U).val x),wkpGradientCLM W.val x⟫_ℝ)
        (domainMeasure Omega) ∧
      Integrable (fun x => F x*wkpBaseCoordinateCLM W.val x)
        (domainMeasure Omega) ∧
      (∫ x,⟪WeightedCalderon.fluxDerivative p (gamma x) (a x)
          (wkpGradientCLM (toNativeH01 U).val x),wkpGradientCLM W.val x⟫_ℝ
        ∂domainMeasure Omega) =
        ∫ x,F x*wkpBaseCoordinateCLM W.val x ∂domainMeasure Omega := by
  have hGrad (Y : H01 Omega) :
      h01Gradient Y =ᵐ[domainMeasure Omega]
        (wkpGradientCLM (toNativeH01 Y).val : Space n → Space n) := by
    simpa only [h01Gradient,toNativeH01,domainMeasure] using!
      (h1Gradient_eq_native_ae Y.val)
  have hPair (Y : H01 Omega) :
      (fun x => matrixPairDensity (linearizedConductivity p gamma a)
        (h01Gradient U) (h01Gradient Y) x) =ᵐ[domainMeasure Omega]
      (fun x => ⟪WeightedCalderon.fluxDerivative p (gamma x) (a x)
        (wkpGradientCLM (toNativeH01 U).val x),
        wkpGradientCLM (toNativeH01 Y).val x⟫_ℝ) := by
    filter_upwards [hGrad U,hGrad Y] with x hU hY
    rw [matrixPairDensity_linearized_eq_flux,hU,hY]
  have hLoad (Y : H01 Omega) :
      (fun x => f x*h01Base Y x) =ᵐ[domainMeasure Omega]
        (fun x => F x*wkpBaseCoordinateCLM (toNativeH01 Y).val x) := by
    filter_upwards [hF] with x hx
    rw [hx,h01Base_eq_native]
  constructor
  · intro hU W
    let Y : H01 Omega := ofNativeH01 W
    obtain ⟨hi,hl,he⟩ := hU.2 (h01Base Y) (h01Gradient Y)
      (h1_memW1p Omega Y.val) Y.property
    have hp := hPair Y
    have hf := hLoad Y
    rw [toNative_ofNative_H01] at hp hf
    exact ⟨hi.congr hp,hl.congr hf,
      (integral_congr_ae hp).symm.trans (he.trans (integral_congr_ae hf))⟩
  · intro hU
    refine ⟨h1_memW1p Omega U.val,?_⟩
    intro phi hphi hM hz
    obtain ⟨Y,⟨hYbase,hYgrad⟩,_hUnique⟩ :=
      exists_unique_H01_of_memW12_hasZeroTrace Omega phi hphi hM hz
    obtain ⟨hi,hl,he⟩ := hU (toNativeH01 Y)
    have hpRaw : (fun x => matrixPairDensity (linearizedConductivity p gamma a)
        (h01Gradient U) (h01Gradient Y) x) =ᵐ[domainMeasure Omega]
        (fun x => matrixPairDensity (linearizedConductivity p gamma a)
          (h01Gradient U) hphi x) := by
      filter_upwards [hYgrad] with x hx
      simp only [matrixPairDensity,hx]
    have hp := (hPair Y).symm.trans hpRaw
    have hfRaw : (fun x => f x*h01Base Y x) =ᵐ[domainMeasure Omega]
        (fun x => f x*phi x) := by
      filter_upwards [hYbase] with x hx
      rw [hx]
    have hf := (hLoad Y).symm.trans hfRaw
    exact ⟨hi.congr hp,hl.congr hf,
      (integral_congr_ae hp).symm.trans (he.trans (integral_congr_ae hf))⟩

end PalomarPaper
end
