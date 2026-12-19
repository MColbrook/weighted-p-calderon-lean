module

public import CompactCoefficientBounds

/-! Actual compact coefficient and gradient readings provide true common
positive/upper/log-gradient-ratio budgets. Continuity in the coefficient and
gradient sup norms remains explicit; no PDE equicontinuity, C1-alpha embedding,
Schauder estimate or nonlinear boundary regularity is asserted.
Codex AI, using Mathlib compact extrema (Apache-2.0). -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem exists_uniform_norm_bound_on_compact_family
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup E]
    (K : Set X) (hK : IsCompact K) (G : X → C(Y,E)) (hG : Continuous G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ y, ‖G x y‖ ≤ M := by
  let F : X × Y → ℝ := fun z => ‖G z.1 z.2‖
  have hF : Continuous F := by fun_prop
  have hS : IsCompact (K ×ˢ (univ : Set Y)) := hK.prod isCompact_univ
  by_cases hne : (K ×ˢ (univ : Set Y)).Nonempty
  · obtain ⟨w,hw,hmax⟩ := hS.exists_isMaxOn hne hF.continuousOn
    refine ⟨max (F w) 0,le_max_right _ _,?_⟩
    intro x hx y
    have hs : (x,y) ∈ K ×ˢ (univ : Set Y) := ⟨hx,mem_univ _⟩
    exact (hmax hs).trans (le_max_left _ _)
  · refine ⟨0,le_rfl,?_⟩
    intro x hx y
    exact (hne ⟨(x,y),hx,mem_univ _⟩).elim

theorem exists_uniform_weight_gradient_budgets_on_compact_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x, SmoothPositiveWeight D.carrier (γ x))
    (hcoef : Continuous (fun x => smoothWeightClosureMap D (γ x) (hγ x)))
    (G : X → C(closure (D.carrier : Set (Space n)),Space n))
    (hG : Continuous G)
    (hGrep : ∀ x (y : closure (D.carrier : Set (Space n))),
      G x y = gradient (γ x) y) :
    ∃ c C N : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ N ∧
      ∀ x ∈ K, ∀ y ∈ closure (D.carrier : Set (Space n)),
        c ≤ γ x y ∧ γ x y ≤ C ∧ ‖gradient (γ x) y‖ ≤ N ∧
          ‖gradient (γ x) y‖ / γ x y ≤ N / c := by
  letI : CompactSpace (closure (D.carrier : Set (Space n))) :=
    (isCompact_iff_compactSpace).mp D.bounded.isCompact_closure
  obtain ⟨c,C,hc,hC,hbounds⟩ :=
    exists_uniform_positive_bounds_on_compact_family K hK
      (fun x => smoothWeightClosureMap D (γ x) (hγ x)) hcoef
      (by intro x _ y; exact (hγ x).2 y y.property)
  obtain ⟨N,hN,hgrad⟩ :=
    exists_uniform_norm_bound_on_compact_family K hK G hG
  refine ⟨c,C,N,hc,hC,hN,?_⟩
  intro x hx y hy
  have hb := hbounds x hx ⟨y,hy⟩
  change c ≤ γ x y ∧ |γ x y| ≤ C at hb
  have hg : ‖gradient (γ x) y‖ ≤ N := by
    simpa only [hGrep] using hgrad x hx ⟨y,hy⟩
  have hp : 0 < γ x y := (hγ x).2 y hy
  refine ⟨hb.1,(le_abs_self _).trans hb.2,hg,?_⟩
  apply (div_le_div_iff₀ hp hc).2
  exact (mul_le_mul_of_nonneg_right hg hc.le).trans
    (mul_le_mul_of_nonneg_left hb.1 hN)

end WeightedCalderon.WeakProblem
