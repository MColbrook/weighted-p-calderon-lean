module

public import FiniteNoncriticalBackgroundCompact

/-! The genuine continuous coefficient restriction supplies its own sup-norm
error controller. Thus the finite-background theorem need not assume a
separate coefficient-error certificate. Genuine whole-family closure gradient
equicontinuity remains explicit; no uniform PDE Holder estimate is asserted.
Author: Codex AI. Reuse the separately reviewed actual finite-background
chain and Mathlib continuous-map sup norm (Apache-2.0). -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

def smoothWeightClosureMap {n : ℕ} (D : SmoothBoundedDomain n)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    C(closure (D.carrier : Set (Space n)),ℝ) := by
  refine ⟨fun y => γ y, ?_⟩
  obtain ⟨W,hsub,hs⟩ := hγ.1
  exact (hs.continuousOn.mono hsub).restrict

theorem exists_actual_coefficient_controller_of_continuous_closure_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (γ : X → Space n → ℝ)
    (Γ : X → C(closure (D.carrier : Set (Space n)),ℝ))
    (hΓ : Continuous Γ)
    (hrep : ∀ x (y : closure (D.carrier : Set (Space n))), Γ x y = γ x y) :
    ∃ σ : X → X → ℝ,
      (∀ x₀ x, 0 ≤ σ x₀ x) ∧
      (∀ x, ContinuousAt (σ x) x) ∧
      (∀ x, σ x x = 0) ∧
      (∀ x₀ x y, y ∈ closure (D.carrier : Set (Space n)) →
        |γ x y - γ x₀ y| ≤ σ x₀ x) ∧
      ∀ x₀ x, ∀ᵐ y ∂domainMeasure D.carrier,
        |γ x y - γ x₀ y| ≤ σ x₀ x := by
  letI : CompactSpace (closure (D.carrier : Set (Space n))) :=
    (isCompact_iff_compactSpace).mp D.bounded.isCompact_closure
  let σ : X → X → ℝ := fun x₀ x => ‖Γ x - Γ x₀‖
  have hpoint : ∀ x₀ x y, y ∈ closure (D.carrier : Set (Space n)) →
      |γ x y - γ x₀ y| ≤ σ x₀ x := by
    intro x₀ x y hy
    have h := (Γ x - Γ x₀).norm_coe_le_norm ⟨y,hy⟩
    change ‖Γ x ⟨y,hy⟩ - Γ x₀ ⟨y,hy⟩‖ ≤ σ x₀ x at h
    rw [hrep x ⟨y,hy⟩,hrep x₀ ⟨y,hy⟩] at h
    simpa only [Real.norm_eq_abs] using h
  refine ⟨σ, (fun _ _ => norm_nonneg _), ?_, ?_, hpoint, ?_⟩
  · intro x
    exact (hΓ.continuousAt.sub continuousAt_const).norm
  · intro x
    simp only [σ,sub_self,norm_zero]
  · intro x₀ x
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with y hy
    exact hpoint x₀ x y (subset_closure hy)

theorem exists_actual_finite_noncritical_backgrounds_of_continuous_coefficients_and_equicontinuity
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x, SmoothPositiveWeight D.carrier (γ x))
    (hcoef : Continuous (fun x => smoothWeightClosureMap D (γ x) (hγ x)))
    (U : X → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) → Space n → ℝ)
    (G : X → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) → Space n → Space n)
    (hU : ∀ x f, IsWeakSolution D.carrier p (γ x) (U x f) (G x f))
    (htrace : ∀ x f, SameTrace D.carrier p (U x f) (f : Space n → ℝ)
      (G x f) (gradient (f : Space n → ℝ)))
    (heq : ∀ f, Equicontinuous
      (fun x (y : closure (D.carrier : Set (Space n))) => G x f y)) :
    ∃ (N : ℕ) (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) (c : ℝ),
      1 ≤ N ∧ 0 < c ∧
      ∀ x ∈ K, ∃ i : Fin N,
        IsWeakSolution D.carrier p (γ x) (U x (f i)) (G x (f i)) ∧
        SameTrace D.carrier p (U x (f i)) ((f i) : Space n → ℝ)
          (G x (f i)) (gradient ((f i) : Space n → ℝ)) ∧
        ∀ y ∈ closure (D.carrier : Set (Space n)),
          c ≤ ‖G x (f i) y‖ ∧ G x (f i) y ≠ 0 := by
  obtain ⟨σ,hσ,hσcont,hσzero,_hpoint,hclose⟩ :=
    exists_actual_coefficient_controller_of_continuous_closure_family
      D γ (fun x => smoothWeightClosureMap D (γ x) (hγ x)) hcoef
      (by intro x y; rfl)
  exact exists_actual_finite_noncritical_backgrounds_on_compact_class_of_equicontinuity
    D hn p hp K hK γ hγ σ hσ hσcont hσzero hclose U G hU htrace heq

end WeightedCalderon.WeakProblem
