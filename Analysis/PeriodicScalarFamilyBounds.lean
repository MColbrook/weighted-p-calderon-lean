module

public import ScaledPhaseBounds

/-! Simultaneous all-order bounds for a finite collection of true periodic families. -/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι α : Type} [Fintype ι] [Fintype α]

theorem finite_periodicFamilies_uniform_scaled_bounds (b : ι)
    (F : α → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hF : ∀ a, ContDiff ℝ ∞ (F a)) (T : ℝ) (hT : 0 < T)
    (hFp : ∀ a, IsFastPeriodicFamily T (F a))
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) :
    ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ∀ k : ℕ, k ≤ r → ∀ is : Fin k → ι, ∀ a, ∀ x ∈ K,
        |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
          (phaseFamilyPullback b (fun _ => 0) (F a) h) x| ≤ B := by
  classical
  intro r
  have hexist (a : α) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ k ≤ r, ∀ is : Fin k → ι, ∀ y ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
        |iteratedPhaseOperator b (fun _ => 0) (F a) (List.ofFn is) ((y, s), h)| ≤ B :=
    iteratedPhaseOperator_uniform_bound_order b (fun _ => 0) (F a) contDiff_const (hF a)
      T hT (hFp a) K hK r
  choose B hB hbound using hexist
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a ha => hB a), ?_⟩
  intro h hh hh1 k hk is a x hx
  have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) (F a)
    contDiff_const (hF a) h hh (List.ofFn is) x
  simp only [List.length_ofFn] at hcalc
  rw [hcalc]
  exact (hbound a k hk is x hx _ h hh1).trans
    (Finset.single_le_sum (fun c hc => hB c) (Finset.mem_univ a))

theorem fastPeriodicFamily_add (T : ℝ) (F G : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hF : IsFastPeriodicFamily T F) (hG : IsFastPeriodicFamily T G) :
    IsFastPeriodicFamily T (fun z => F z + G z) := by
  intro h x s
  exact congrArg₂ (· + ·) (hF h x s) (hG h x s)

theorem fastPeriodicFamily_mul (T : ℝ) (F G : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hF : IsFastPeriodicFamily T F) (hG : IsFastPeriodicFamily T G) :
    IsFastPeriodicFamily T (fun z => F z * G z) := by
  intro h x s
  exact congrArg₂ (· * ·) (hF h x s) (hG h x s)

theorem fastPeriodicFamily_sum (T : ℝ) (F : α → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hF : ∀ a, IsFastPeriodicFamily T (F a)) :
    IsFastPeriodicFamily T (fun z => ∑ a, F a z) := by
  intro h x s
  apply Finset.sum_congr rfl
  intro a ha
  exact hF a h x s

end

end WeightedCalderon.Profile
