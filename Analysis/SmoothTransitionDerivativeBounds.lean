module

public import PDE.Analysis.Calculus.SmoothTransitionDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Actual global first and second derivative bounds for the smooth transition

The genuine derivative of Mathlib's smooth transition has compact
support, by the pinned PDEAtlas proof. Smoothness bounds its derivative
and the next derivative on that true compact support; outside it the
actual first and second derivatives vanish. One finite numerical budget
is thus constructed, rather than supplied as a cutoff premise.
Reuse: Mathlib compactness/calculus and pinned PDEAtlas Apache2.0
transition compact-support proof. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_smoothTransition_first_second_derivative_bounds :
    ∃ B1 B2 : ℝ,0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ t : ℝ,|deriv Real.smoothTransition t| ≤ B1 ∧
        |deriv (deriv Real.smoothTransition) t| ≤ B2 := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have hDD : Continuous (deriv (deriv Real.smoothTransition)) := hD.continuous_deriv (by simp)
  have hK := PDE.Analysis.hasCompactSupport_deriv_smoothTransition
  obtain ⟨B1,hB1⟩ := hK.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨B2,hB2⟩ := hK.exists_bound_of_continuousOn hDD.continuousOn
  refine ⟨max 0 B1,max 0 B2,le_max_left _ _,le_max_left _ _,?_⟩
  intro t
  by_cases ht : t ∈ tsupport (deriv Real.smoothTransition)
  · have hb1 : |deriv Real.smoothTransition t| ≤ B1 := by
      simpa only [Real.norm_eq_abs] using hB1 t ht
    have hb2 : |deriv (deriv Real.smoothTransition) t| ≤ B2 := by
      simpa only [Real.norm_eq_abs] using hB2 t ht
    exact ⟨hb1.trans (le_max_right _ _),hb2.trans (le_max_right _ _)⟩
  · rw [image_eq_zero_of_notMem_tsupport ht,deriv_of_notMem_tsupport ht,abs_zero]
    exact ⟨le_max_left _ _,le_max_left _ _⟩


end WeightedCalderon.CriticalRegularity
