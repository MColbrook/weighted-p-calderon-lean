module

public import BoundaryJoinedTestForcing

/-! Actual support of the genuine compact DJ forcing's physical L2 source
class. A direct AE-representative proof is cached before any weighted
completion context; no source or inverse-action premise is included.
Codex AI; reuses actual forcing/support and Mathlib AE. -/

set_option autoImplicit false
set_option quotPrecheck false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility WeightedCalderon.GreenSource
open SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} (p : ℝ) (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1)))
    (hγR : ContDiffOn ℝ ∞ γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a Γ))

local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hne" => (fun x hx ↦ (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).2)
local notation "hRΩ" => ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)


local notation "forcing" => boundaryJoinedTestForcing p D γ a haCont Γ hγR haR

 theorem boundaryJoinedTestForcing_source_supported
    (K : Set (Space (m+1))) (φ : SmoothTest Ropen)
    (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K →
      regularTestSource D.carrier Ropen D.bounded hRΩ (forcing φ) x = 0 := by
  have hAE := regularTestSource_ae D.carrier Ropen D.bounded hRΩ (forcing φ)
  have hs := boundaryJoinedTestForcing_tsupport_subset p D γ a haCont Γ hγR haR φ
  filter_upwards [hAE] with x hx hxK
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun ht => hxK (hφK (hs ht)))

end WeightedCalderon.SuperquadraticSource
end
