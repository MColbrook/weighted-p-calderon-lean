module

public import TestConjugation

/-! The exact quadratic source weight and actual conjugated coordinate derivatives. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def quadraticPhase (K : ℝ) (a : Fin n) (x : Space n) : ℝ :=
  (-K / 2) * waveCoordinate a x ^ 2

theorem quadraticPhase_contDiff (K : ℝ) (a : Fin n) :
    ContDiff ℝ ∞ (quadraticPhase K a) := by
  unfold quadraticPhase
  have ha := (waveCoordinate a).contDiff (n := ∞)
  fun_prop

theorem quadraticPhase_hasFDerivAt (K : ℝ) (a : Fin n) (x : Space n) :
    HasFDerivAt (quadraticPhase K a)
      ((-K * waveCoordinate a x) • waveCoordinate a) x := by
  unfold quadraticPhase
  convert! (((waveCoordinate a).hasFDerivAt (x := x)).pow 2).const_mul (-K / 2) using 1
  ext v
  simp <;> ring

theorem quadraticPhase_direction_axial (K : ℝ) (a : Fin n) (x : Space n) :
    fderiv ℝ (quadraticPhase K a) x (EuclideanSpace.basisFun (Fin n) ℝ a) =
      -K * waveCoordinate a x := by
  rw [(quadraticPhase_hasFDerivAt K a x).fderiv]
  simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply]

theorem quadraticPhase_direction_other (K : ℝ) (a j : Fin n) (hja : j ≠ a) (x : Space n) :
    fderiv ℝ (quadraticPhase K a) x (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
  rw [(quadraticPhase_hasFDerivAt K a x).fderiv]
  simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply, hja.symm]

theorem quadraticConjugation_other_coordinate (K : ℝ) (a j : Fin n) (hja : j ≠ a) :
    exponentialConjugation (Ω := Ω) (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (coordinateTestDerivative j) = coordinateTestDerivative j := by
  rw [exponentialConjugation_coordinate]
  have hm : (multiplier
      (fun x => fderiv ℝ (quadraticPhase K a) x (EuclideanSpace.basisFun (Fin n) ℝ j))
      (directionalDerivative_contDiff _ _ (quadraticPhase_contDiff K a)) :
        Module.End ℝ (SmoothTest Ω)) = 0 := by
    ext φ x
    change fderiv ℝ (quadraticPhase K a) x (EuclideanSpace.basisFun (Fin n) ℝ j) * φ x = 0
    rw [quadraticPhase_direction_other K a j hja]
    ring
  rw [hm, add_zero]

theorem quadraticConjugation_shifted_axial (p h K : ℝ) (a : Fin n) :
    exponentialConjugation (Ω := Ω) (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (scaledAxialDerivative h a - constantOperator (p / 2)) =
        scaledAxialDerivative h a + axialMultiplier p h K a := by
  rw [map_sub, exponentialConjugation_constant]
  simp only [scaledAxialDerivative, map_smul, exponentialConjugation_coordinate]
  ext φ x
  change h * (coordinateTestDerivative a φ x +
      fderiv ℝ (quadraticPhase K a) x (EuclideanSpace.basisFun (Fin n) ℝ a) * φ x) -
        (p / 2) * φ x =
    h * coordinateTestDerivative a φ x + axialPotential p h K a x * φ x
  rw [quadraticPhase_direction_axial]
  simp only [axialPotential]
  ring


end

end WeightedCalderon.CompactTest
