module

public import OriginalInteriorClassicalGradient
public import AllOriginalInteriorC1

/-!
# Identification with the actual Mathlib classical gradient

The scalar representative is constructed from the true original weak
Dirichlet solution. Its literal Frechet derivative is converted to the
Mathlib Riesz gradient, so the resulting continuous field is the actual
classical gradient, and represents the original weak gradient a.e.
This retains the all p>1 interior scope; no closure regularity is inferred.
Reuse: Mathlib's kernel-checked Riesz gradient identity. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set WeakProblem
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem original_weak_solution_has_actual_interior_classical_gradient_of_one_lt {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f)) :
    ∃ v : Space n → ℝ,ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) ∧
      ContinuousOn (gradient v) (D.carrier : Set (Space n)) ∧
      v =ᵐ[volume.restrict D.carrier] u ∧
      gradient v =ᵐ[volume.restrict D.carrier] g ∧
      ∀ x ∈ D.carrier,HasFDerivAt v (innerSL ℝ (gradient v x)) x := by
  obtain ⟨v,a,hvC,haC,hva,haa,hvd⟩ :=
    original_weak_solution_has_interior_C1_representative_of_one_lt
      D hn p hp γ hγ f hf u g hu ht
  have hgrad : EqOn (gradient v) a (D.carrier : Set (Space n)) :=
    fun x hx => actual_gradient_eq_of_hasFDerivAt_innerSL (hvd x hx)
  have hgradAE : gradient v =ᵐ[volume.restrict D.carrier] a :=
    ae_restrict_of_forall_mem D.carrier.isOpen.measurableSet hgrad
  refine ⟨v,hvC,haC.congr hgrad,hva,hgradAE.trans haa,?_⟩
  intro x hx
  rw [hgrad hx]
  exact hvd x hx


end WeightedCalderon.CriticalRegularity
