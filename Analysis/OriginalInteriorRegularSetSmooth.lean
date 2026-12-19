module

public import OriginalRegularSetBootstrap
public import WeakRepresentativeTransport

/-!
# Every actual original weak Dirichlet background is smooth on its literal regular set

For every real p>1 and dimension at least two, actual original weak data
construct one true C1 representative with its actual Mathlib gradient.
It is an actual W1p weak Dirichlet solution with the original same trace.
Its gradient has the proved genuine local interior Holder exponent.
Both the representative and its actual gradient are C-infinity on the
literal open set where that gradient is nonzero. H2, C2, coefficients,
differentiated equations and every analytic estimate are constructed in
the preceding actual source chain; none is a source theorem premise.
No boundary/closure regularity is inferred.
Author: Codex AI; reused pinned weak PDE, genuine
capped limits, Schauder/autonomous bootstrap and trace attributions remain.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem original_weak_solution_has_actual_smooth_regular_set {n : ℕ}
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
      (∀ x ∈ D.carrier,HasFDerivAt v (innerSL ℝ (gradient v x)) x) ∧
      (∀ (z : Space n) (s : ℝ),0 < s → closedBall z s ⊆ D.carrier →
        ∃ (r : ℝ) (K α : ℝ≥0),0 < r ∧ r ≤ s ∧ 0 < α ∧ α < 1 ∧
          HolderOnWith K α (gradient v) (ball z r)) ∧
      IsOpen ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (gradient v) ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) := by
  obtain ⟨v,hv,ha,hvu,hag,hdv,hHolder⟩ := original_weak_solution_has_actual_local_C1_holder_gradient
    D hn p hp γ hγ f hf u g hu ht
  have hsol := original_weak_solution_congr_ae hvu.symm hag.symm hu
  have htrace := original_sameTrace_congr_ae hvu.symm hag.symm ht
  obtain ⟨hReg,hSmooth,hGradientSmooth⟩ := original_C1_representative_is_smooth_on_actual_regular_set
    D hn p hp γ hγ f hf u g hu ht v hv ha hvu hag
  exact ⟨v,hsol,htrace,hv,ha,hvu,hag,hdv,hHolder,hReg,hSmooth,hGradientSmooth⟩


end WeightedCalderon.CriticalRegularity
