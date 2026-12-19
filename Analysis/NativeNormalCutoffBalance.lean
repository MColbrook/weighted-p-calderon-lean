module

public import NativeNormalPrimitiveCross

/-! Exact native squared-cutoff balance for the true ALL-H1 normal law.
The cutoff test is constructed by cutoffCLM, and every true weak row is
computed from the actual Leibniz rule. No trace, symmetry, ellipticity,
desired test identity or energy estimate is assumed. This generic balance
is to be applied to the already constructed full-normal source law;
it does not assert a reflected PDE or boundary regularity.
Reuse attributed genuine native cutoff and finite Hilbert calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem native_allH1_squaredCutoff_balance {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : Fin n→Fin n→DerivLp n ∞ Ω)
    (N : WkpSpaceOn n 1 2 Ω) (F : Fin n→DerivLp n 2 Ω)
    (hEq : ∀ v : WkpSpaceOn n 1 2 Ω,
      nativeMatrixBilinear C
        (fun j => wkpCoordinateCLM (singleDerivIndex n j) N)
        (fun i => wkpCoordinateCLM (singleDerivIndex n i) v)=
      -(∑ i,⟪F i,wkpCoordinateCLM (singleDerivIndex n i) v⟫_ℝ))
    (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let Z := fun i : Fin n =>
      (∑ j,multiplicationCoefficientOperator C i j
        (wkpCoordinateCLM (singleDerivIndex n j) N))+F i
    (∑ i,⟪Z i,q • (q • wkpCoordinateCLM (singleDerivIndex n i) T)⟫_ℝ)=
      -2*(∑ i,⟪Z i,q •
        (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)⟫_ℝ) := by
  classical
  dsimp only
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let Z := fun i : Fin n =>
    (∑ j,multiplicationCoefficientOperator C i j
      (wkpCoordinateCLM (singleDerivIndex n j) N))+F i
  let v := cutoffCLM (squaredCutoff η) T
  have hz : (∑ i,⟪Z i,wkpCoordinateCLM (singleDerivIndex n i) v⟫_ℝ)=0 := by
    have h := hEq v
    simp only [nativeMatrixBilinear] at h
    simp only [Z,inner_add_left,sum_inner,Finset.sum_add_distrib]
    linarith only [h]
  have hvd (i : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n i) v=
        q • (q • wkpCoordinateCLM (singleDerivIndex n i) T)+
          (q • (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)+
            q • (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)) := by
    rw [native_H1_cutoff_derivative,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) •
      wkpCoordinateCLM (singleDerivIndex n i) T+_=_ 
    simp only [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rfl
  simp_rw [hvd] at hz
  simp only [inner_add_right,Finset.sum_add_distrib] at hz
  change (∑ i,⟪Z i,q • (q • wkpCoordinateCLM (singleDerivIndex n i) T)⟫_ℝ)=_
  linarith only [hz]

end WeightedCalderon.CriticalRegularity
