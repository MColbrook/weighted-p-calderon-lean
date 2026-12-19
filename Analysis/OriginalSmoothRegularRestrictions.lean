module

public import OriginalInteriorRegularSetSmooth

/-!
# Actual original compact-test equations on every true regular subdomain

The full original W0p weak equation yields the literal canonical ambient
compact-test integral on any actual open interior subdomain. The actual
source constructor simultaneously supplies one classical weak Dirichlet
representative and C-infinity of it and its gradient on every open subset
of its literal regular set. This directly permits restriction to the true
regular component used by physical source/Green continuation; no assumed
component agreement, global noncriticality or source equation is added.
Author: Codex AI; reused original compact tests and
the actual original regular-set bootstrap retain their attributions.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set WeakProblem
open scoped ENNReal NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actual_original_compact_test_equation_on_open_subset {n : ℕ}
    (D : SmoothBoundedDomain n) (p : ℝ) (γ v : Space n → ℝ)
    (hv : IsWeakSolution D.carrier p γ v (gradient v))
    (R : TopologicalSpace.Opens (Space n)) (hRΩ : (R : Set (Space n)) ⊆ D.carrier)
    (φ : SmoothTest R) :
    (∫ x : Space n,⟪flux p (γ x) (gradient v x),gradient (φ : Space n → ℝ) x⟫_ℝ)=0 := by
  let ψ : SmoothTest D.carrier :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hRΩ⟩
  exact hv.compact_test_flux_eq_zero D ψ

theorem exists_actual_original_regular_subset_data {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f)) :
    ∃ v : Space n → ℝ,
      IsWeakSolution D.carrier p γ v (gradient v) ∧
      SameTrace D.carrier p v f (gradient v) (gradient f) ∧
      ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) ∧
      ContinuousOn (gradient v) (D.carrier : Set (Space n)) ∧
      v =ᵐ[volume.restrict D.carrier] u ∧
      gradient v =ᵐ[volume.restrict D.carrier] g ∧
      IsOpen ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) ∧
      ∀ R : TopologicalSpace.Opens (Space n),
        (R : Set (Space n)) ⊆ (D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0} →
        ContDiffOn ℝ (⊤ : ℕ∞) v (R : Set (Space n)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (gradient v) (R : Set (Space n)) ∧
        ∀ φ : SmoothTest R,
          (∫ x : Space n,⟪flux p (γ x) (gradient v x),gradient (φ : Space n → ℝ) x⟫_ℝ)=0 := by
  obtain ⟨v,hv,htrace,hC1,hCont,hvu,hag,_,_,hReg,hSmooth,hGradientSmooth⟩ :=
    original_weak_solution_has_actual_smooth_regular_set D hn p hp γ hγ f hf u g hu ht
  refine ⟨v,hv,htrace,hC1,hCont,hvu,hag,hReg,?_⟩
  intro R hR
  exact ⟨hSmooth.mono hR,hGradientSmooth.mono hR,
    actual_original_compact_test_equation_on_open_subset D p γ v hv R (hR.trans inter_subset_left)⟩


end WeightedCalderon.CriticalRegularity
