module
public import MatrixBoundaryDirichletState
public import MatrixSameCutoffSymmetry
public import NativePositiveMatrixEnergy

/-! The genuine bounded-matrix gradient energy on two native H1 states.
Its bilinearity and symmetry use the actual coordinate classes, and its
H10 test restriction is the existing variational form. This allows a
smooth-boundary lift and its constructed Dirichlet correction to be
compared without assuming a boundary DN identity.
New proof assembly: Codex AI. Attributed native
matrix multiplication, bounded forms and unshifted inverse reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (Space n)}

 def nativeH1MatrixEnergy (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (U V : H¹(Ω)) : ℝ :=
  nativeMatrixBilinear A
    (fun j => wkpCoordinateCLM (singleDerivIndex n j) U)
    (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)

 theorem nativeH1MatrixEnergy_sub_left (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (U V W : H¹(Ω)) :
    nativeH1MatrixEnergy A (U-V) W=
      nativeH1MatrixEnergy A U W-nativeH1MatrixEnergy A V W := by
  simp only [nativeH1MatrixEnergy,nativeMatrixBilinear,map_sub,inner_sub_left,
    Finset.sum_sub_distrib]

 theorem nativeH1MatrixEnergy_sub_right (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (U V W : H¹(Ω)) :
    nativeH1MatrixEnergy A U (V-W)=
      nativeH1MatrixEnergy A U V-nativeH1MatrixEnergy A U W := by
  simp only [nativeH1MatrixEnergy,nativeMatrixBilinear,map_sub,inner_sub_right,
    Finset.sum_sub_distrib]

 theorem nativeH1MatrixEnergy_symmetric (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hA : AESymmetricCoefficient A) (U V : H¹(Ω)) :
    nativeH1MatrixEnergy A U V=nativeH1MatrixEnergy A V U :=
  native_matrix_bilinear_symmetric A hA _ _

 theorem nativeH1MatrixEnergy_H10_right (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (U : H¹(Ω)) (v : H¹₀(Ω)) :
    nativeH1MatrixEnergy A U v.val=
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v := by
  rfl

end WeightedCalderon.GreenSource
