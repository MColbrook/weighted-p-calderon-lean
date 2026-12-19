module

public import PeriodicScalarFamilyBounds
public import SecondOrderAdjointBound

/-!
# Actual Q and Q* bounds from genuine periodic coefficient families

The constants are obtained from compactness and periodicity. The bound is
for the literal derivative operator and its true integration-by-parts
formal adjoint, using actual L2 norms and the literal test H² sum.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem scaledCoefficientDerivative_twice_eq (h : ℝ) (i j : Fin n)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space n) :
    scaledCoefficientDerivative h j (scaledCoefficientDerivative h i f) x =
      h ^ 2 * iteratedCoordinateDerivative [j, i] f x := by
  change h * coordinateDerivative j (fun y => h * coordinateDerivative i f y) x = _
  rw [coordinateDerivative_const_mul j h _ x ((coordinateDerivative_contDiff i f hf).differentiable (by simp) x)]
  simp only [iteratedCoordinateDerivative]
  ring

def periodicFamilyTestRemainder (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) : Module.End ℝ (SmoothTest Ω) :=
  scaledSecondOrderTestOperator h
    (phaseFamilyPullback b (fun _ => 0) (F (.inl ())) h)
      (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inl ())) h)
    (fun i => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inl i))) h)
      (fun i => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inr (.inl i))) h)
    (fun i j => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inr (i, j)))) h)
      (fun i j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inr (.inr (i, j)))) h)

def periodicFamilyTestRemainderAdjoint (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) : Module.End ℝ (SmoothTest Ω) :=
  scaledSecondOrderTestFormalAdjoint h
    (phaseFamilyPullback b (fun _ => 0) (F (.inl ())) h)
      (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inl ())) h)
    (fun i => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inl i))) h)
      (fun i => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inr (.inl i))) h)
    (fun i j => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inr (i, j)))) h)
      (fun i j => phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF (.inr (.inr (i, j)))) h)

theorem periodicFamilyTestRemainder_formalAdjoint (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (h : ℝ) (φ ψ : SmoothTest Ω) :
    pairing (periodicFamilyTestRemainder b F hF h φ) ψ =
      pairing φ (periodicFamilyTestRemainderAdjoint b F hF h ψ) :=
  scaledSecondOrderTest_formalAdjoint h _ _ _ _ _ _ φ ψ

theorem exists_periodicFamilyTestRemainder_norm_bound (b : Fin n)
    (F : (Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) → (Space n × ℝ) × ℝ → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (T : ℝ) (hT : 0 < T)
    (hFp : ∀ t, IsFastPeriodicFamily T (F t))
    (K : Set (Space n)) (hK : IsCompact K) (hΩK : (Ω : Set (Space n)) ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ φ : SmoothTest Ω,
      ‖toL2 (periodicFamilyTestRemainder b F hF h φ)‖ +
        ‖toL2 (periodicFamilyTestRemainderAdjoint b F hF h φ)‖ ≤ h * C * testH2Norm h φ := by
  obtain ⟨B, hB, hbound⟩ := finite_periodicFamilies_uniform_scaled_bounds b F hF T hT hFp K hK 2
  have hjet (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (w : List (Fin n)) (hw : w.length ≤ 2)
      (t : Unit ⊕ (Fin n ⊕ (Fin n × Fin n))) (x : Space n) (hx : x ∈ Ω) :
      |h ^ w.length * iteratedCoordinateDerivative w
        (phaseFamilyPullback b (fun _ => 0) (F t) h) x| ≤ B := by
    simpa only [List.ofFn_get] using hbound h hh.ne' (by rwa [abs_of_pos hh]) w.length hw w.get t x (hΩK hx)
  refine ⟨B + secondOrderAdjointConstant n B, ?_, fun h hh hh1 φ => ?_⟩
  · unfold secondOrderAdjointConstant
    positivity
  · let f0 := phaseFamilyPullback b (fun _ => 0) (F (.inl ())) h
    let f1 := fun i => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inl i))) h
    let f2 := fun i j => phaseFamilyPullback b (fun _ => 0) (F (.inr (.inr (i, j)))) h
    have hf0 : ContDiff ℝ ∞ f0 := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h
    have hf1 (i) : ContDiff ℝ ∞ (f1 i) := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h
    have hf2 (i j) : ContDiff ℝ ∞ (f2 i j) := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const (hF _) h
    have h0 (x : Space n) (hx : x ∈ Ω) : |f0 x| ≤ B := by
      simpa only [List.length_nil, pow_zero, iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inl ()) x hx
    have h1 (i) (x : Space n) (hx : x ∈ Ω) : |f1 i x| ≤ B := by
      simpa only [List.length_nil, pow_zero, iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inr (.inl i)) x hx
    have h2 (i j) (x : Space n) (hx : x ∈ Ω) : |f2 i j x| ≤ B := by
      simpa only [List.length_nil, pow_zero, iteratedCoordinateDerivative, one_mul] using hjet h hh hh1 [] (by simp) (.inr (.inr (i, j))) x hx
    have h1D (i) (x : Space n) (hx : x ∈ Ω) : |scaledCoefficientDerivative h i (f1 i) x| ≤ B := by
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, pow_one, iteratedCoordinateDerivative,
        scaledCoefficientDerivative, coordinateDerivative] using hjet h hh hh1 [i] (by simp) (.inr (.inl i)) x hx
    have h2D (i j l) (x : Space n) (hx : x ∈ Ω) : |scaledCoefficientDerivative h l (f2 i j) x| ≤ B := by
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, pow_one, iteratedCoordinateDerivative,
        scaledCoefficientDerivative, coordinateDerivative] using hjet h hh hh1 [l] (by simp) (.inr (.inr (i, j))) x hx
    have h2DD (i j) (x : Space n) (hx : x ∈ Ω) :
        |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (f2 i j)) x| ≤ B := by
      rw [scaledCoefficientDerivative_twice_eq h i j (f2 i j) (hf2 i j) x]
      simpa only [List.length_cons, List.length_nil] using hjet h hh hh1 [j, i] (by simp) (.inr (.inr (i, j))) x hx
    have hforward := scaledSecondOrderTestOperator_norm_bound h hh.le f0 hf0 f1 hf1 f2 hf2 B hB h0 h1 h2 φ
    have hadjoint := scaledSecondOrderTestFormalAdjoint_norm_bound h hh.le f0 hf0 f1 hf1 f2 hf2 B hB h0 h1 h1D h2
      (fun i j => h2D i j i) (fun i j => h2D i j j) h2DD φ
    change ‖toL2 (scaledSecondOrderTestOperator h f0 hf0 f1 hf1 f2 hf2 φ)‖ +
        ‖toL2 (scaledSecondOrderTestFormalAdjoint h f0 hf0 f1 hf1 f2 hf2 φ)‖ ≤ _
    calc
      _ ≤ h * B * testH2Norm h φ + h * secondOrderAdjointConstant n B * testH2Norm h φ := add_le_add hforward hadjoint
      _ = _ := by ring

end

end WeightedCalderon.CompactTest
