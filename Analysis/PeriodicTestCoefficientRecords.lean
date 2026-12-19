module

public import PerturbedModel
public import PeriodicTestOperatorBounds

/-! Actual periodic coefficients instantiate the seven proved perturbation bounds. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def periodicFamilyTestCoefficients (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) : SmoothTestCoefficients n where
  zeroth := phaseFamilyPullback b (fun _ => 0) (F (.inl ())) h
  first i := phaseFamilyPullback b (fun _ => 0) (F (.inr (.inl i))) h
  second i j := phaseFamilyPullback b (fun _ => 0) (F (.inr (.inr (i, j)))) h
  zeroth_smooth := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h
  first_smooth i := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h
  second_smooth i j := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h

theorem periodicFamilyTestCoefficients_operator (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) :
    (periodicFamilyTestCoefficients b F hF h).operator (Ω := Ω) h =
      periodicFamilyTestRemainder b F hF h := rfl

theorem periodicFamilyTestCoefficients_formalAdjoint (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) :
    (periodicFamilyTestCoefficients b F hF h).formalAdjoint (Ω := Ω) h =
      periodicFamilyTestRemainderAdjoint b F hF h := rfl

theorem exists_periodicFamilyTestCoefficients_bounds (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (T : ℝ) (hT : 0 < T)
    (hFp : ∀ t, IsFastPeriodicFamily T (F t))
    (K : Set (Space n)) (hK : IsCompact K) (hΩK : (Ω : Set (Space n)) ⊆ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      TestCoefficientBounds Ω h B (periodicFamilyTestCoefficients b F hF h) := by
  obtain ⟨B, hB, hbound⟩ := finite_periodicFamilies_uniform_scaled_bounds b F hF T hT hFp K hK 2
  have hjet (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (w : List (Fin n)) (hw : w.length ≤ 2)
      (t : Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) (x : Space n) (hx : x ∈ Ω) :
      |h ^ w.length * iteratedCoordinateDerivative w
        (phaseFamilyPullback b (fun _ => 0) (F t) h) x| ≤ B := by
    simpa only [List.ofFn_get] using hbound h hh.ne' (by rwa [abs_of_pos hh]) w.length hw w.get t x (hΩK hx)
  refine ⟨B, hB, fun h hh hh1 => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [periodicFamilyTestCoefficients, List.length_nil, pow_zero,
      iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inl ()) x hx
  · intro i x hx
    simpa only [periodicFamilyTestCoefficients, List.length_nil, pow_zero,
      iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inr (.inl i)) x hx
  · intro i x hx
    simpa only [periodicFamilyTestCoefficients, List.length_cons, List.length_nil,
      Nat.zero_add, pow_one, iteratedCoordinateDerivative, scaledCoefficientDerivative,
      coordinateDerivative] using hjet h hh hh1 [i] (by simp) (.inr (.inl i)) x hx
  · intro i j x hx
    simpa only [periodicFamilyTestCoefficients, List.length_nil, pow_zero,
      iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inr (.inr (i, j))) x hx
  · intro i j x hx
    simpa only [periodicFamilyTestCoefficients, List.length_cons, List.length_nil,
      Nat.zero_add, pow_one, iteratedCoordinateDerivative, scaledCoefficientDerivative,
      coordinateDerivative] using hjet h hh hh1 [i] (by simp) (.inr (.inr (i, j))) x hx
  · intro i j x hx
    simpa only [periodicFamilyTestCoefficients, List.length_cons, List.length_nil,
      Nat.zero_add, pow_one, iteratedCoordinateDerivative, scaledCoefficientDerivative,
      coordinateDerivative] using hjet h hh hh1 [j] (by simp) (.inr (.inr (i, j))) x hx
  · intro i j x hx
    rw [scaledCoefficientDerivative_twice_eq h i j _
      ((periodicFamilyTestCoefficients b F hF h).second_smooth i j) x]
    simpa only [periodicFamilyTestCoefficients, List.length_cons, List.length_nil]
      using hjet h hh hh1 [j, i] (by simp) (.inr (.inr (i, j))) x hx

end

end WeightedCalderon.CompactTest
