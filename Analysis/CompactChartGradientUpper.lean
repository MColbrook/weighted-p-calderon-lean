module

public import ChartGradientRange

/-! A real compact chart selects the actual forward-adjoint norm bound before
every vector/state/amplitude. This complements the already proved inverse
bound, using actual compact derivative norms rather than a supplied singular
value or matrix budget. Codex AI; Mathlib compact
continuous norm bounds and operator-adjoint isometry are reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_compact_chart_gradient_upper_bound {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ K, ∀ z : EuclideanSpace ℝ (Fin n),
      ‖chartGradientMap E y z‖ ≤ B*‖z‖ := by
  obtain ⟨C,hC⟩ := (hK.image hEi.continuous).exists_bound_of_continuousOn
    (hE.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro y hy z
  calc
    ‖chartGradientMap E y z‖ ≤
        ‖(fderiv ℝ (fun x => E x) (E.symm y)).adjoint‖*‖z‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 1*‖z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [LinearIsometryEquiv.norm_map]
      exact (hC _ (mem_image_of_mem _ hy)).trans (le_max_left _ _)

end WeightedCalderon.CriticalRegularity
