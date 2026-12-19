module
public import FullPaperRightInverseOperatorBridge
public import FullPaperLocalFiniteApproximation
/-! Locality of the ACTUAL transformed linearization in the physical log weight.
The Frechet derivative in Z is unchanged by equality of the weight value;
the slow row derivatives agree by genuine neighborhood equality.
Codex AI, using Mathlib's kernel-checked derivative locality. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem linearizedDerivative_eq_logWeight_at {n : ℕ} (p : ℝ)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (c1 c2 : Space (n+2) → ℝ) (h : ℝ) (i j : Fin (n+2)) (y : Space (n+2))
    (hEq : c1 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
      (finiteAmplitudeFamily d.theta M) y)=
      c2 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
        (finiteAmplitudeFamily d.theta M) y)) :
    linearizedDerivative p d M c1 h i j y=linearizedDerivative p d M c2 h i j y := by
  dsimp only [linearizedDerivative]
  rw [hEq]

theorem transformedLinearizedOperator_eq_logWeight_of_eventual {n : ℕ}
    (p : ℝ) (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (c1 c2 f : Space (n+2) → ℝ) (h : ℝ) {y : Space (n+2)}
    (hEq : (fun z => c1 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
      (finiteAmplitudeFamily d.theta M) z))=ᶠ[𝓝 y]
        (fun z => c2 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M) z))) :
    transformedLinearizedOperator p d M c1 h f y=
      transformedLinearizedOperator p d M c2 h f y := by
  have hRows (i : Fin (n+2)) :
      shiftedLinearizedRow p d M c1 h f i=ᶠ[𝓝 y]
        shiftedLinearizedRow p d M c2 h f i := by
    filter_upwards [hEq] with z hz
    apply Finset.sum_congr rfl
    intro j _
    rw [linearizedDerivative_eq_logWeight_at p d M c1 c2 h i j z hz]
  dsimp only [transformedLinearizedOperator]
  have hyEq : c1 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
      (finiteAmplitudeFamily d.theta M) y)=
    c2 (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
      (finiteAmplitudeFamily d.theta M) y) := hEq.self_of_nhds
  rw [hyEq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(coordinatePartial_eventuallyEq i (hRows i)).self_of_nhds,(hRows i).self_of_nhds]

theorem transformedLinearizedOperator_eqOn_logWeight {n : ℕ}
    (p : ℝ) (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (c1 c2 : Space (n+2) → ℝ) (h : ℝ) (A B : Set (Space (n+2))) (hB : IsOpen B)
    (hEq : EqOn c1 c2 B)
    (hInv : Continuous (correctedFlattenInverse p h
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)))
    (hAB : MapsTo (correctedFlattenInverse p h
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)) A B)
    (f : Space (n+2) → ℝ) :
    EqOn (transformedLinearizedOperator p d M c1 h f)
      (transformedLinearizedOperator p d M c2 h f) A := by
  intro y hy
  apply transformedLinearizedOperator_eq_logWeight_of_eventual
  filter_upwards [(hB.preimage hInv).mem_nhds (hAB hy)] with z hz
  exact hEq hz

end PalomarPaper
