module

public import CompactC1FieldBudget
public import NativeSmoothTangentDatum

/-! Actual smooth datum gives ONE quantitative positive window budget.
Genuine compact C1 mean-value bounds are constructed for every coordinate
derivative and synchronized over the true finite index set. A large
center datum derivative therefore stays above half its value on every
radius satisfying the actual source jet inequality. The outside C
precedes amplitudes, levels, radii, centers and original caps/states.
No unknown gradient C0, datum modulus or Lipschitz certificate is assumed.
This is the numerical geometry input for the complementary large
tangential-datum boundary branch. Codex AI;
attributed Mathlib/actual compact C1 field calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smooth_datum_positive_window_budget {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ C : ℝ,0 < C ∧ ∀ x ∈ K,∀ i : Fin n,∀ (μ a R : ℝ),
      R ≤ 1 → C*R ≤ a*μ/2 → a*μ ≤ PDE.partialDeriv i f x →
      ∀ y : EuclideanSpace ℝ (Fin n),dist y x ≤ R → a*μ/2 ≤ PDE.partialDeriv i f y := by
  classical
  have hg (i : Fin n) : ContDiff ℝ 1 (PDE.partialDeriv i f) := by
    have hh := PDE.contDiff_top_iteratedPartialDeriv hf [i]
    simpa only [PDE.iteratedPartialDeriv] using hh.of_le (by simp)
  have hi (i : Fin n) := exists_uniform_C1_field_budget_near_compact
    (PDE.partialDeriv i f) (hg i) K hK
  choose C hC hBudget using hi
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  let C0 := max B 1
  have hC0 : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine ⟨C0,hC0,?_⟩
  intro x hx i μ a R hR hCR hcenter y hy
  have hCi : C i ≤ C0 := (hB (Set.mem_range_self i)).trans (le_max_left B 1)
  have hdiff := (hBudget i x hx y (hy.trans hR)).2
  have hnum := mul_le_mul_of_nonneg_right hCi (dist_nonneg : 0 ≤ dist y x)
  have hnumR := mul_le_mul_of_nonneg_left hy hC0.le
  rw [Real.norm_eq_abs] at hdiff
  have hl := (abs_le.mp (hdiff.trans (hnum.trans hnumR))).1
  linarith only [hl,hCR,hcenter]

end WeightedCalderon.CriticalRegularity
