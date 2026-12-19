module
public import FullPaperUniformMatrixSourceBridge
public import NativeMatrixGradientForm
import Mathlib.Tactic
/-! Full raw zero-trace matrix weak forms agree with the genuine native
H10 form for ANY essentially bounded realized matrix. Every rough test is
retained. Directly adapted from FullPaperUniformMatrixSourceBridge and
NativeMatrixGradientForm; their Mathlib/PDEAtlas attribution is retained.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isMatrixWeakSolution_iff_native_matrix {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n)) (C : MatrixField n)
    (A : Fin n → Fin n → DerivLp n ∞ (Omega : Set (Space n)))
    (hA : ∀ i j,(A i j : Space n → ℝ) =ᵐ[domainMeasure Omega]
      fun x => C x i j)
    (f : Space n → ℝ) (F : DerivLp n 2 (Omega : Set (Space n)))
    (hF : (F : Space n → ℝ) =ᵐ[domainMeasure Omega] f)
    (U : H01 Omega) :
    IsMatrixWeakSolution Omega C f (h01Base U) (h01Gradient U) ↔
    ∀ W : H10SpaceOn n (Omega : Set (Space n)),
      variableCoeffForm (multiplicationCoefficientOperator A) (toNativeH01 U) W =
        loadFunctional F W := by
  have hGrad (Y : H01 Omega) :
      h01Gradient Y =ᵐ[domainMeasure Omega]
        (wkpGradientCLM (toNativeH01 Y).val : Space n → Space n) := by
    simpa only [h01Gradient,toNativeH01,domainMeasure] using!
      (h1Gradient_eq_native_ae Y.val)
  have hPair (Y : H01 Omega) :
      (fun x => matrixPairDensity C (h01Gradient U) (h01Gradient Y) x)
        =ᵐ[domainMeasure Omega]
      (fun x => ∑ i,∑ j,A i j x*
        (wkpGradientCLM (toNativeH01 U).val x) j*
        (wkpGradientCLM (toNativeH01 Y).val x) i) := by
    filter_upwards [hGrad U,hGrad Y,ae_all_iff.mpr
      (fun i => ae_all_iff.mpr (fun j => hA i j))] with x hU hY hAx
    simp only [matrixPairDensity,hU,hY]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by rw [hAx i j]))
  have hLoad (Y : H01 Omega) :
      (fun x => f x*h01Base Y x) =ᵐ[domainMeasure Omega]
        (fun x => F x*wkpBaseCoordinateCLM (toNativeH01 Y).val x) := by
    filter_upwards [hF] with x hx
    rw [hx,h01Base_eq_native]
  have hForm (Y : H01 Omega) :=
    matrix_form_eq_gradient_sum A (toNativeH01 U).val (toNativeH01 Y)
  constructor
  · intro hU W
    let Y : H01 Omega := ofNativeH01 W
    obtain ⟨hi,hl,he⟩ := hU.2 (h01Base Y) (h01Gradient Y)
      (h1_memW1p Omega Y.val) Y.property
    have hp := hPair Y
    have hf := hLoad Y
    have heq := (integral_congr_ae hp).symm.trans (he.trans (integral_congr_ae hf))
    have hh := hForm Y
    rw [toNative_ofNative_H01] at heq hh
    exact hh.2.trans (heq.trans (loadFunctional_eq_integral F W).symm)
  · intro hU
    refine ⟨h1_memW1p Omega U.val,?_⟩
    intro phi hphi hM hz
    obtain ⟨Y,⟨hYbase,hYgrad⟩,_hUnique⟩ :=
      exists_unique_H01_of_memW12_hasZeroTrace Omega phi hphi hM hz
    have hh := hForm Y
    have hi := hh.1
    have hl := (Lp.memLp F).integrable_mul
      (Lp.memLp (wkpBaseCoordinateCLM (toNativeH01 Y).val))
    have he := hh.2.symm.trans ((hU (toNativeH01 Y)).trans
      (loadFunctional_eq_integral F (toNativeH01 Y)))
    have hpRaw : (fun x => matrixPairDensity C
        (h01Gradient U) (h01Gradient Y) x) =ᵐ[domainMeasure Omega]
        (fun x => matrixPairDensity C (h01Gradient U) hphi x) := by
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
