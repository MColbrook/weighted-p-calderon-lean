module
public import FullPaperMatrixH1TraceSourceBridge
public import FullPaperRawH01SourceBridge
public import MatrixPhysicalBoundaryForm
public import FullPaperMatrixSourceBridge
/-! Every raw H01 test and every full H1 graph keep the literal bounded
matrix energy. The native and ordinary weak equations are equivalent
for an arbitrary actual bounded matrix, without a DJ restriction.
Codex AI; attributed native coordinate energy and weak graph reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.CriticalRegularity
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeH1MatrixEnergy_eq_pure {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n)) (A : MatrixField n)
    (B : Fin n→Fin n→DerivLp n ∞ (Omega : Set (Space n)))
    (hMatch : ∀ i j,(B i j : Space n→ℝ)=ᵐ[domainMeasure Omega] fun x => A x i j)
    (U V : Hk n 1 (Omega : Set (Space n))) :
    Integrable (matrixPairDensity A (h1Gradient U) (h1Gradient V))
      (domainMeasure Omega) ∧
    nativeH1MatrixEnergy B (toNativeHk U) (toNativeHk V)=
      ∫ x,matrixPairDensity A (h1Gradient U) (h1Gradient V) x
        ∂domainMeasure Omega := by
  classical
  have hRows : ∀ᵐ x ∂domainMeasure Omega,∀ i j : Fin n,B i j x=A x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hMatch i j
  have hPair := native_matrix_bilinear_integral B
    (fun j => wkpCoordinateCLM (singleDerivIndex n j) (toNativeHk U))
    (fun i => wkpCoordinateCLM (singleDerivIndex n i) (toNativeHk V))
  have heq : (fun x => ∑ i,∑ j,B i j x *
      wkpCoordinateCLM (singleDerivIndex n j) (toNativeHk U) x *
      wkpCoordinateCLM (singleDerivIndex n i) (toNativeHk V) x)
      =ᵐ[domainMeasure Omega]
      matrixPairDensity A (h1Gradient U) (h1Gradient V) := by
    filter_upwards [hRows,wkpGradientCLM_apply_ae (toNativeHk U),
      wkpGradientCLM_apply_ae (toNativeHk V),
      h1Gradient_eq_native_ae U,h1Gradient_eq_native_ae V] with x hx hu hv hU hV
    simp only [matrixPairDensity,hU,hV]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hx i j,hu j,hv i]
    rfl
  exact ⟨hPair.1.congr heq,hPair.2.trans (integral_congr_ae heq)⟩

theorem isMatrixWeakSolution_zero_iff_native {n : ℕ}
    (Omega : TopologicalSpace.Opens (Space n)) (A : MatrixField n)
    (B : Fin n→Fin n→DerivLp n ∞ (Omega : Set (Space n)))
    (hMatch : ∀ i j,(B i j : Space n→ℝ)=ᵐ[domainMeasure Omega] fun x => A x i j)
    (U : Hk n 1 (Omega : Set (Space n))) :
    IsMatrixWeakSolution Omega A (fun _ => 0) (hkBase U) (h1Gradient U) ↔
      ∀ W : H¹₀((Omega : Set (Space n))),
        interiorVariableCoeffForm (multiplicationCoefficientOperator B)
          (toNativeHk U) W=0 := by
  constructor
  · intro hU W
    let Y : H01 Omega := ofNativeH01 W
    have hPair := nativeH1MatrixEnergy_eq_pure Omega A B hMatch U Y.val
    have hN : toNativeHk Y.val=W.val := toNative_ofNative_Hk W.val
    rw [hN] at hPair
    have h := hU.2 (h01Base Y) (h01Gradient Y)
      (h1_memW1p Omega Y.val) Y.property
    simpa only [zero_mul,integral_zero,nativeH1MatrixEnergy_H10_right]
      using hPair.2.trans h.2.2
  · intro hU
    refine ⟨h1_memW1p Omega U,?_⟩
    intro phi hphi hM hz
    obtain ⟨Y,⟨hYbase,hYgrad⟩,_hUnique⟩ :=
      exists_unique_H01_of_memW12_hasZeroTrace Omega phi hphi hM hz
    have hPair := nativeH1MatrixEnergy_eq_pure Omega A B hMatch U Y.val
    have heq : matrixPairDensity A (h1Gradient U) (h01Gradient Y)
        =ᵐ[domainMeasure Omega] matrixPairDensity A (h1Gradient U) hphi := by
      filter_upwards [hYgrad] with x hx
      simp only [matrixPairDensity,hx]
    refine ⟨hPair.1.congr heq,by simp,?_⟩
    calc
      _ = nativeH1MatrixEnergy B (toNativeHk U) (toNativeH01 Y).val :=
        (integral_congr_ae heq).symm.trans hPair.2.symm
      _ = 0 := by rw [nativeH1MatrixEnergy_H10_right,hU]
      _ = _ := by simp

end PalomarPaper
end
