module
public import NativeVectorNegativeTesting
public import AtlasFreeCutoffEnergy
public import NativePositiveMatrixEnergy

/-! True positive-metric energy for divergence forcing represented as A V.
No positive global lower eigenvalue is used. The exact cutoff law gives
B(X,X)+2B(X,Y)=B(Z,X)+2B(Z,Y). Positivity of X+2Y-Z then yields
B(X,X)<=4B(Y,Y)+B(Z,Z). The second theorem constructs that literal balance
from the actual native one-test equation and genuine cutoff derivative.
Reuse: attributed NativePositiveMatrixEnergy and actual PDEAtlas cutoff
calculus; new algebra and native assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem native_matrix_bilinear_sub_smul_left
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y Z : Fin n → DerivLp n 2 Ω) (r : ℝ) :
    nativeMatrixBilinear A (X-r • Y) Z =
      nativeMatrixBilinear A X Z-r*nativeMatrixBilinear A Y Z := by
  simp only [nativeMatrixBilinear,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,
    inner_sub_left,real_inner_smul_left,Finset.sum_sub_distrib,Finset.mul_sum]

theorem native_matrix_bilinear_sub_smul_right
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y Z : Fin n → DerivLp n 2 Ω) (r : ℝ) :
    nativeMatrixBilinear A X (Y-r • Z) =
      nativeMatrixBilinear A X Y-r*nativeMatrixBilinear A X Z := by
  simp only [nativeMatrixBilinear,Pi.sub_apply,Pi.smul_apply,
    inner_sub_right,real_inner_smul_right,Finset.sum_sub_distrib,Finset.mul_sum]

theorem native_positive_metric_energy_of_vector_balance
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient A) (hp : AEPositiveSemidefiniteCoefficient A)
    (X Y Z : Fin n → DerivLp n 2 Ω)
    (hBalance : nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
      nativeMatrixBilinear A Z X+2*nativeMatrixBilinear A Z Y) :
    nativeMatrixBilinear A X X ≤
      4*nativeMatrixBilinear A Y Y+nativeMatrixBilinear A Z Z := by
  have hPos := native_matrix_bilinear_nonneg A hp
    ((X-(-2 : ℝ) • Y)-(1 : ℝ) • Z)
  rw [native_matrix_bilinear_quadratic,
    native_matrix_bilinear_quadratic,
    native_matrix_bilinear_sub_smul_left,
    native_matrix_bilinear_sub_smul_right] at hPos
  rw [native_matrix_bilinear_symmetric A hs Y X] at hPos
  rw [native_matrix_bilinear_symmetric A hs Z X,
    native_matrix_bilinear_symmetric A hs Z Y] at hPos hBalance
  nlinarith only [hPos,hBalance]

theorem actual_cutoff_metric_vector_energy
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient A) (hp : AEPositiveSemidefiniteCoefficient A)
    (V : Fin n → DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (v : H10SpaceOn n Ω)
    (hv : v.val=cutoffCLM (squaredCutoff η) T)
    (hEq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
      nativeMatrixBilinear A V (fun i => derivCoordCLM i v)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i •
      wkpBaseCoordinateCLM T
    let Z := fun i : Fin n => (q • V i : DerivLp n 2 Ω)
    nativeMatrixBilinear A X X ≤
      4*nativeMatrixBilinear A Y Y+nativeMatrixBilinear A Z Z := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i
  let t := wkpBaseCoordinateCLM T
  let dt := fun i : Fin n => wkpCoordinateCLM (singleDerivIndex n i) T
  let X := fun i : Fin n => q • dt i
  let Y := fun i : Fin n => d i • t
  let Z := fun i : Fin n => (q • V i : DerivLp n 2 Ω)
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • X i+(q • Y i+q • Y i) := by
    rw [native_admissible_cutoff_derivative (squaredCutoff η) T v hv,
      partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • dt i+_=_
    simp only [testFunctionLpTop_mul,←lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪A i j • dt j,derivCoordCLM i v⟫_ℝ =
      ⟪A i j • X j,X i⟫_ℝ+2*⟪A i j • X j,Y i⟫_ℝ := by
    rw [hvd,inner_add_right,inner_add_right]
    simp only [←Lp.inner_lpSMul_left q,lpSMul_top_top_two_comm q (A i j)]
    ring
  have hload (i j : Fin n) : ⟪A i j • V j,derivCoordCLM i v⟫_ℝ =
      ⟪A i j • Z j,X i⟫_ℝ+2*⟪A i j • Z j,Y i⟫_ℝ := by
    rw [hvd,inner_add_right,inner_add_right]
    simp only [←Lp.inner_lpSMul_left q,lpSMul_top_top_two_comm q (A i j)]
    ring
  have hw : (∑ i : Fin n,∑ j : Fin n,⟪A i j • dt j,derivCoordCLM i v⟫_ℝ) =
      ∑ i : Fin n,∑ j : Fin n,⟪A i j • V j,derivCoordCLM i v⟫_ℝ := hEq
  simp only [hpr,hload,Finset.sum_add_distrib,←Finset.mul_sum] at hw
  have hBalance : nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
      nativeMatrixBilinear A Z X+2*nativeMatrixBilinear A Z Y := hw
  exact native_positive_metric_energy_of_vector_balance A hs hp X Y Z hBalance

end WeightedCalderon.CriticalRegularity
