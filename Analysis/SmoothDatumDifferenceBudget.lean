module

public import SmoothDatumPositiveWindow

/-! One actual compact-neighborhood first-derivative difference budget for
every smooth datum coordinate. The genuine compact C1 field theorem and
finite index set choose the constant before all centers/radii/amplitudes.
No modulus or numerical jet certificate is assumed. This quantitative
upper/lower difference form complements the earlier positive-window lemma.
Codex AI; attributed Mathlib compact mean-value and
the accepted CompactC1FieldBudget assembly. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smooth_datum_component_difference_budget {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ C : ℝ,0 < C ∧ ∀ x ∈ K,∀ i : Fin n,
      ∀ y : EuclideanSpace ℝ (Fin n),dist y x ≤ 1 →
        |PDE.partialDeriv i f y-PDE.partialDeriv i f x| ≤ C*dist y x := by
  classical
  have hg (i : Fin n) : ContDiff ℝ 1 (PDE.partialDeriv i f) := by
    have hh := PDE.contDiff_top_iteratedPartialDeriv hf [i]
    simpa only [PDE.iteratedPartialDeriv] using hh.of_le (by simp)
  have hi (i : Fin n) := exists_uniform_C1_field_budget_near_compact
    (PDE.partialDeriv i f) (hg i) K hK
  choose C hC hBudget using hi
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  let C0 := max B 1
  refine ⟨C0,lt_of_lt_of_le zero_lt_one (le_max_right B 1),?_⟩
  intro x hx i y hy
  have hCi : C i ≤ C0 := (hB (Set.mem_range_self i)).trans (le_max_left B 1)
  have hh := (hBudget i x hx y hy).2
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hCi dist_nonneg)

end WeightedCalderon.CriticalRegularity
