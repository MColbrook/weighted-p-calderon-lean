module

public import UniformTensorBounds
public import WeightedMeasure

/-! Compactness derives the quantitative coefficient/gradient bounds used
by the globally noncritical specialization from continuity and pointwise
nonvanishing on the actual closed domain. This does not assert that a
nonlinear weak solution has a continuous gradient: that separate nonlinear
regularity theorem remains an explicit obligation.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter

variable {n : ℕ}

theorem continuous_gradient_positive_bounds
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    (hnz : ∀ x ∈ closure (D.carrier : Set (Space n)), a x ≠ 0) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ x ∈ closure (D.carrier : Set (Space n)), δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ N := by
  have hK := D.bounded.isCompact_closure
  have hne := D.nonempty.mono subset_closure
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne ha.norm
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne ha.norm
  refine ⟨‖a x‖, ‖a y‖ + 1, norm_pos_iff.mpr (hnz x hx), ?_, ?_⟩
  · linarith [norm_nonneg (a y)]
  · intro z hz
    exact ⟨hmin hz, (hmax hz).trans (by linarith)⟩

theorem continuousOn_closure_gradient_aestronglyMeasurable
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) :
    AEStronglyMeasurable a (domainMeasure D.carrier) := by
  classical
  have hc : ContinuousOn a (D.carrier : Set (Space n)) := ha.mono subset_closure
  have hm : Measurable ((D.carrier : Set (Space n)).piecewise a (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const D.carrier.isOpen.measurableSet
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  simp [hx]

theorem exists_uniform_nondegenerate_background_bounds
    (D : SmoothBoundedDomain n) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    (hnz : ∀ x ∈ closure (D.carrier : Set (Space n)), a x ≠ 0) :
    ∃ c C δ N : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < δ ∧ 0 < N ∧
      AEStronglyMeasurable γ (domainMeasure D.carrier) ∧
      AEStronglyMeasurable a (domainMeasure D.carrier) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, δ ≤ ‖a x‖) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N) := by
  obtain ⟨c, hc, hclo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C, hC, hChi⟩ := hγ.bounded_on_closure D
  obtain ⟨δ, N, hδ, hN, haBound⟩ := continuous_gradient_positive_bounds D a ha hnz
  refine ⟨c, C, δ, N, hc, hC, hδ, hN, hγ.aestronglyMeasurable,
    continuousOn_closure_gradient_aestronglyMeasurable D a ha, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hclo x (subset_closure hx)
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (le_abs_self (γ x)).trans (hChi x (subset_closure hx))
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (haBound x (subset_closure hx)).1
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (haBound x (subset_closure hx)).2

theorem continuousOn_closure_gradient_memLp
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) (P : ENNReal) :
    MemLp a P (domainMeasure D.carrier) := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  obtain ⟨N, hN⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn ha
  apply MemLp.of_bound (continuousOn_closure_gradient_aestronglyMeasurable D a ha) N
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hN x (subset_closure hx)

end WeightedCalderon.WeakProblem

end
