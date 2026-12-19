module

public import ContinuousCoefficientBackgroundFamily

/-! Compact positive coefficient families have one true positive floor and one
upper bound. A continuous compact family of their actual gradient readings also
has one common bound. These are topological consequences of actual continuity
and positivity, not PDE regularity or a C1-alpha embedding certificate.
Codex AI. Mathlib compact extrema and continuous evaluation retain
their Apache-2.0 attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem exists_uniform_positive_bounds_on_compact_family
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (K : Set X) (hK : IsCompact K) (Γ : X → C(Y,ℝ)) (hΓ : Continuous Γ)
    (hpos : ∀ x ∈ K, ∀ y, 0 < Γ x y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x ∈ K, ∀ y, c ≤ Γ x y ∧ |Γ x y| ≤ C := by
  let F : X × Y → ℝ := fun z => Γ z.1 z.2
  have hF : Continuous F := by fun_prop
  have hS : IsCompact (K ×ˢ (univ : Set Y)) := hK.prod isCompact_univ
  by_cases hne : (K ×ˢ (univ : Set Y)).Nonempty
  · obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hne hF.continuousOn
    obtain ⟨w,hw,hmax⟩ := hS.exists_isMaxOn hne hF.continuousOn
    refine ⟨F z,max (F w) 1,hpos z.1 hz.1 z.2,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    intro x hx y
    have hs : (x,y) ∈ K ×ˢ (univ : Set Y) := ⟨hx,mem_univ _⟩
    refine ⟨hmin hs,?_⟩
    rw [abs_of_pos (hpos x hx y)]
    exact (hmax hs).trans (le_max_left _ _)
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro x hx y
    exact (hne ⟨(x,y),hx,mem_univ _⟩).elim

end WeightedCalderon.WeakProblem
