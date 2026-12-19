module

public import FiniteNoncriticalBackgroundFamily

/-! The actual finite-background assembly also covers an EMPTY compact coefficient class. The empty case uses one genuine zero smooth compact test and positive margin one; the conclusion is vacuous on that class. Genuine family equicontinuity remains explicit. Author: Codex AI; reuse the checked actual family theorem and Mathlib finite/empty-set logic. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem exists_actual_finite_noncritical_backgrounds_on_compact_class_of_equicontinuity
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x, SmoothPositiveWeight D.carrier (γ x))
    (σ : X → X → ℝ)
    (hσ : ∀ x₀ x, 0 ≤ σ x₀ x)
    (hσcont : ∀ x, ContinuousAt (σ x) x)
    (hσzero : ∀ x, σ x x = 0)
    (hclose : ∀ x₀ x, ∀ᵐ y ∂domainMeasure D.carrier,
      |γ x y - γ x₀ y| ≤ σ x₀ x)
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
  classical
  by_cases hk : K.Nonempty
  · exact exists_actual_finite_noncritical_backgrounds_of_equicontinuous_family
      D hn p hp K hK hk γ hγ σ hσ hσcont hσzero hclose U G hU htrace heq
  · refine ⟨1, (fun _ => 0), 1, by omega, by norm_num, ?_⟩
    intro x hx
    exact (hk ⟨x, hx⟩).elim

end WeightedCalderon.WeakProblem
