module

public import FullLinearCoefficientFamilies

/-! The literal full nondivergence test operator and its exact model decomposition. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem secondOrderTestOperator_congr_coefficients (h : ℝ)
    {f0 g0 : Space n → ℝ} {hf0 : ContDiff ℝ ∞ f0} {hg0 : ContDiff ℝ ∞ g0}
    {f1 g1 : Fin n → Space n → ℝ} {hf1 : ∀ i, ContDiff ℝ ∞ (f1 i)}
    {hg1 : ∀ i, ContDiff ℝ ∞ (g1 i)}
    {f2 g2 : Fin n → Fin n → Space n → ℝ} {hf2 : ∀ i j, ContDiff ℝ ∞ (f2 i j)}
    {hg2 : ∀ i j, ContDiff ℝ ∞ (g2 i j)}
    (h0 : f0 = g0) (h1 : f1 = g1) (h2 : f2 = g2) :
    secondOrderTestOperator (Ω := Ω) h f0 hf0 f1 hf1 f2 hf2 =
      secondOrderTestOperator h g0 hg0 g1 hg1 g2 hg2 := by
  subst g0
  subst g1
  subst g2
  rfl
theorem productModelForward_eq_secondOrderTestOperator (a b : Fin n) (hab : a ≠ b)
    (p h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    productModelForward (Ω := Ω) p h a b k hk =
      secondOrderTestOperator h (fun _ => p - 1) contDiff_const
        (fun j _ => if j = a then p else 0) (fun _ => contDiff_const)
        (diagonalModelMatrix h a b k) (diagonalModelMatrix_contDiff h a b k hk) := by
  classical
  have hz : divergenceZerothCoefficient h a (modelLeftDrift p a) (diagonalModelMatrix h a b k) =
      fun _ => p - 1 := by
    funext x
    simp [divergenceZerothCoefficient, diagonalModel_firstCoefficient p h a b k hk]
  have hd : divergenceDriftCoefficient h a (modelLeftDrift p a) (diagonalModelMatrix h a b k) =
      fun j _ => if j = a then p else 0 := by
    funext j x
    simp only [divergenceDriftCoefficient, diagonalModel_firstCoefficient p h a b k hk]
    by_cases hj : j = a
    · subst j
      simp [diagonalModelMatrix]
    · simp [hj, diagonalModelMatrix, Ne.symm hj]
  rw [← shiftedDiagonalModel_eq_productModel p h a b hab k hk,
    shiftedWeightedDivergenceTest_collected]
  exact secondOrderTestOperator_congr_coefficients h hz hd rfl

def fullLinearTestOperator (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    Module.End ℝ (SmoothTest Ω) :=
  secondOrderTestOperator h
    (phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inl ())) h)
    (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (fullLinearCoefficientFamily_contDiff a b p E G hE hG _) h)
    (fun j => phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inl j))) h)
    (fun j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (fullLinearCoefficientFamily_contDiff a b p E G hE hG _) h)
    (fun i j => phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inr (i,j)))) h)
    (fun i j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (fullLinearCoefficientFamily_contDiff a b p E G hE hG _) h)

set_option maxHeartbeats 1000000 in
theorem fullLinearTestOperator_eq_model_add_remainder (a b : Fin n) (hab : a ≠ b)
    (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    fullLinearTestOperator (Ω := Ω) a b p h E G hE hG =
      productModelForward p h a b (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) +
        periodicFamilyTestRemainder b (remainderCoefficientFamily a b p E G)
          (remainderCoefficientFamily_contDiff a b p E G hE hG) h := by
  classical
  let q0 := phaseFamilyPullback b (fun _ => 0) (remainderZerothFamily a b p E G) h
  let q1 := fun j => phaseFamilyPullback b (fun _ => 0) (remainderDriftFamily a b p E G j) h
  let q2 := fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h
  have hq0 : ContDiff ℝ ∞ q0 := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const
    (remainderZerothFamily_contDiff a b p E G hE hG) h
  have hq1 (j) : ContDiff ℝ ∞ (q1 j) := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const
    (remainderDriftFamily_contDiff a b p E G hE hG j) h
  have hq2 (i j) : ContDiff ℝ ∞ (q2 i j) := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hE i j) h
  have hz : phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inl ())) h =
      fun x => (p - 1) + h * q0 x := rfl
  have hd : (fun j => phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inl j))) h) =
      fun j x => (if j = a then p else 0) + h * q1 j x := rfl
  have hA : (fun i j => phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inr (i,j)))) h) =
      fun i j x => diagonalModelMatrix h a b (flattenedModelCoefficient p) i j x + h * q2 i j x := by
    funext i j x
    change phaseFamilyPullback b (fun _ => 0) (modelEntryFamily a b p i j) h x + h * q2 i j x = _
    rw [modelEntryFamily_pullback_eq_diagonal]
  have heq : fullLinearTestOperator (Ω := Ω) a b p h E G hE hG =
      secondOrderTestOperator h (fun x => p - 1 + h * q0 x) (contDiff_const.add (contDiff_const.mul hq0))
        (fun j x => (if j = a then p else 0) + h * q1 j x)
        (fun j => contDiff_const.add (contDiff_const.mul (hq1 j)))
        (fun i j x => diagonalModelMatrix h a b (flattenedModelCoefficient p) i j x + h * q2 i j x)
        (fun i j => (diagonalModelMatrix_contDiff h a b _ (flattenedModelCoefficient_contDiff p) i j).add
          (contDiff_const.mul (hq2 i j))) :=
    secondOrderTestOperator_congr_coefficients h hz hd hA
  rw [heq]
  rw [secondOrderTestOperator_add_scaled h (fun _ => p - 1) q0 contDiff_const hq0
    (fun j _ => if j = a then p else 0) q1 (fun _ => contDiff_const) hq1
    (diagonalModelMatrix h a b (flattenedModelCoefficient p)) q2
    (diagonalModelMatrix_contDiff h a b _ (flattenedModelCoefficient_contDiff p)) hq2]
  rw [← productModelForward_eq_secondOrderTestOperator a b hab p h]
  rfl


end WeightedCalderon.Profile
