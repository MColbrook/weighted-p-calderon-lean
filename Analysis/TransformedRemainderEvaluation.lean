module

public import TransformedRemainderFamilies
public import DiagonalModelDivergence
public import PeriodicTestOperatorBounds

/-! Exact evaluation of the explicit coefficient families and P_h = P_0,h + Q_h. -/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem scaledCoefficientDerivative_phaseFamilyPullback (b i : Fin n)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (h : ℝ) (hh : h ≠ 0) (x : Space n) :
    scaledCoefficientDerivative h i (phaseFamilyPullback b (fun _ => 0) F h) x =
      phaseFamilyPullback b (fun _ => 0) (scaledPhaseOperator b (fun _ => 0) F i) h x :=
  scaled_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) F contDiff_const hF h hh i x

theorem modelEntryFamily_pullback_eq_diagonal (a b : Fin n) (p h : ℝ) (i j : Fin n) :
    phaseFamilyPullback b (fun _ => 0) (modelEntryFamily a b p i j) h =
      diagonalModelMatrix h a b (flattenedModelCoefficient p) i j := by
  classical
  funext x
  simp [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply,
    modelEntryFamily, diagonalModelMatrix, fastCoefficient]

theorem divergenceRemainderFirst_eq_family (a b : Fin n) (p h : ℝ) (hh : h ≠ 0)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (i j : Fin n) (x : Space n) :
    divergenceRemainderFirst h (modelLeftDrift p a)
      (fun i => phaseFamilyPullback b (fun _ => 0) (G i) h)
      (diagonalModelMatrix h a b (flattenedModelCoefficient p))
      (fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h) i j x =
      phaseFamilyPullback b (fun _ => 0) (remainderFirstFamily a b p E G i j) h x := by
  classical
  unfold divergenceRemainderFirst
  rw [scaledCoefficientDerivative_phaseFamilyPullback b i (E i j) (hE i j) h hh x]
  unfold perturbedMatrixCoefficient
  rw [← modelEntryFamily_pullback_eq_diagonal a b p h i j]
  by_cases hi : i = a <;>
    simp [perturbedMatrixCoefficient, phaseFamilyPullback, remainderFirstFamily, modelLeftDrift, hi]

theorem divergenceRemainderZeroth_eq_family (a b : Fin n) (p h : ℝ) (hh : h ≠ 0)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) :
    divergenceRemainderZeroth h a (modelLeftDrift p a)
      (fun i => phaseFamilyPullback b (fun _ => 0) (G i) h)
      (diagonalModelMatrix h a b (flattenedModelCoefficient p))
      (fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h) =
      phaseFamilyPullback b (fun _ => 0) (remainderZerothFamily a b p E G) h := by
  funext x
  unfold divergenceRemainderZeroth
  simp_rw [divergenceRemainderFirst_eq_family a b p h hh E G hE]
  rfl

theorem divergenceRemainderDrift_eq_family (a b : Fin n) (p h : ℝ) (hh : h ≠ 0)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) :
    divergenceRemainderDrift h a (modelLeftDrift p a)
      (fun i => phaseFamilyPullback b (fun _ => 0) (G i) h)
      (diagonalModelMatrix h a b (flattenedModelCoefficient p))
      (fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h) =
      fun j => phaseFamilyPullback b (fun _ => 0) (remainderDriftFamily a b p E G j) h := by
  funext j x
  unfold divergenceRemainderDrift
  simp_rw [divergenceRemainderFirst_eq_family a b p h hh E G hE]
  rfl

theorem actual_periodicCoefficient_model_decomposition (a b : Fin n) (hab : a ≠ b)
    (p h : ℝ) (hh : h ≠ 0)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    let Ep := fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h
    let Gp := fun i => phaseFamilyPullback b (fun _ => 0) (G i) h
    let hEp := fun i j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hE i j) h
    let hGp := fun i => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hG i) h
    let K := diagonalModelMatrix h a b (flattenedModelCoefficient p)
    let hK := diagonalModelMatrix_contDiff h a b (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p)
    shiftedWeightedDivergenceTest (Ω := Ω) h a
      (perturbedDriftCoefficient h (modelLeftDrift p a) Gp)
      (perturbedDriftCoefficient_contDiff h _ _ (modelLeftDrift_contDiff p a) hGp)
      (perturbedMatrixCoefficient h K Ep) (perturbedMatrixCoefficient_contDiff h K Ep hK hEp) =
      productModelForward p h a b (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) +
      periodicFamilyTestRemainder b (remainderCoefficientFamily a b p E G)
        (remainderCoefficientFamily_contDiff a b p E G hE hG) h := by
  dsimp only
  rw [shiftedWeightedDivergenceTest_perturbation h a (modelLeftDrift p a)
    (fun i => phaseFamilyPullback b (fun _ => 0) (G i) h) (modelLeftDrift_contDiff p a)
    (fun i => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hG i) h)
    (diagonalModelMatrix h a b (flattenedModelCoefficient p))
    (fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h)
    (diagonalModelMatrix_contDiff h a b _ (flattenedModelCoefficient_contDiff p))
    (fun i j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hE i j) h),
    shiftedDiagonalModel_eq_productModel p h a b hab]
  simp only [divergenceRemainderZeroth_eq_family a b p h hh E G hE,
    divergenceRemainderDrift_eq_family a b p h hh E G hE]
  rfl

end

end WeightedCalderon.Profile
