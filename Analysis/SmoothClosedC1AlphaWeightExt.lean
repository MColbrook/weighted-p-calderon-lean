module

public import SmoothClosedC1AlphaCoefficient

/-!
# Equality of actual closed C1,alpha weights from equality on the open domain

The coefficient space records true value and gradient readings on the closure;
different ambient representatives outside the domain are immaterial.  Genuine
open-domain germ equality gives equality of actual gradients, and continuity
extends both readings to the closure.  This is the exact coefficient equality
bridge for the final Corollary 6.3 inverse clause.

Reuse: Mathlib eventual-equality gradient congruence and EqOn.of_subset_closure,
and the actual smooth-positive representative specifications.  New proof:
Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The literal closed coefficient points agree once their actual smooth
representatives agree on the actual open domain.  Global ambient equality is
not required. -/
theorem smoothClosedC1AlphaWeight_eq_of_representative_eqOn_domain
    {n : ℕ} (D : SmoothBoundedDomain n) (a : ℝ≥0)
    (u v : SmoothClosedC1AlphaWeight D a)
    (hEq : EqOn (smoothClosedC1AlphaWeightRepresentative u)
      (smoothClosedC1AlphaWeightRepresentative v) (D.carrier : Set (Space n))) :
    u=v := by
  let γu := smoothClosedC1AlphaWeightRepresentative u
  let γv := smoothClosedC1AlphaWeightRepresentative v
  have hu := smoothClosedC1AlphaWeightRepresentative_spec u
  have hv := smoothClosedC1AlphaWeightRepresentative_spec v
  have hγu : ContinuousOn γu (closure (D.carrier : Set (Space n))) := by
    obtain ⟨O, hcl, hs⟩ := hu.1.1
    exact hs.continuousOn.mono hcl
  have hγv : ContinuousOn γv (closure (D.carrier : Set (Space n))) := by
    obtain ⟨O, hcl, hs⟩ := hv.1.1
    exact hs.continuousOn.mono hcl
  have hValue : EqOn γu γv (closure (D.carrier : Set (Space n))) :=
    hEq.of_subset_closure hγu hγv subset_closure (Subset.refl _)
  have hGradOpen : EqOn (gradient γu) (gradient γv)
      (D.carrier : Set (Space n)) := by
    intro x hx
    have hGerm : γu =ᶠ[𝓝 x] γv :=
      Filter.eventually_of_mem (D.carrier.isOpen.mem_nhds hx)
        (fun _ hy => hEq hy)
    exact hGerm.gradient_eq
  have hGrad : EqOn (gradient γu) (gradient γv)
      (closure (D.carrier : Set (Space n))) :=
    hGradOpen.of_subset_closure
      (smooth_positive_weight_actual_gradient_continuous_on_closure D γu hu.1)
      (smooth_positive_weight_actual_gradient_continuous_on_closure D γv hv.1)
      subset_closure (Subset.refl _)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro y
    exact (hu.2.1 y).trans ((hValue y.property).trans (hv.2.1 y).symm)
  · apply ContinuousMap.ext
    intro y
    exact (hu.2.2 y).trans ((hGrad y.property).trans (hv.2.2 y).symm)

/-- Outside-domain representative choices do not enter coefficient equality. -/
theorem smoothClosedC1AlphaWeight_eq_iff_representatives_eqOn_domain
    {n : ℕ} (D : SmoothBoundedDomain n) (a : ℝ≥0)
    (u v : SmoothClosedC1AlphaWeight D a) :
    u=v ↔ EqOn (smoothClosedC1AlphaWeightRepresentative u)
      (smoothClosedC1AlphaWeightRepresentative v) (D.carrier : Set (Space n)) := by
  constructor
  · intro h
    subst v
    exact fun _ _ => rfl
  · exact smoothClosedC1AlphaWeight_eq_of_representative_eqOn_domain D a u v

end WeightedCalderon.CriticalRegularity
