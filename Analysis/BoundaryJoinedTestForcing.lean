module

public import BoundarySourceTestForcing
public import BoundaryJoinedRegular

/-! Cached genuine compact DJ forcing on the literal boundary-joined
regular union. The definition and actual support/L2 identities are proved
before any weighted source-completion context is introduced. This avoids
re-elaborating its dependent open-set/function coercions in a source goal.
No mathematical hypothesis or inverse conclusion is supplied as a field.
Author: Codex AI; earlier actual forcing, source
and accessibility attributions retained. -/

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

 def boundaryJoinedTestForcing (φ : SmoothTest Ropen) : SmoothTest Ropen :=
  regularDJTestForcing Rstar hR p γ a hγR haR hne (sourceSmoothTestOn Ropen φ)

local notation "forcing" => boundaryJoinedTestForcing p D γ a haCont Γ hγR haR

 theorem boundaryJoinedTestForcing_tsupport_subset (φ : SmoothTest Ropen) :
    tsupport (forcing φ : Space (m+1) → ℝ) ⊆ tsupport (φ : Space (m+1) → ℝ) := by
  have h := regularDJTestForcing_tsupport_subset Rstar hR p γ a hγR haR hne
    (sourceSmoothTestOn Ropen φ)
  simpa only [boundaryJoinedTestForcing,sourceSmoothTestOn] using h

 theorem boundaryJoinedTestForcing_ae (φ : SmoothTest Ropen) :
    (regularTestSource D.carrier Ropen D.bounded hRΩ (forcing φ) : Space (m+1) → ℝ)
      =ᵐ[domainMeasure D.carrier]
        (localDJForcingLp Rstar D.carrier hR p γ a hγR haR hne
          (sourceSmoothTestOn Ropen φ) : Space (m+1) → ℝ) := by
  have heq := regularTestSource_DJForcing_eq_localLp D.carrier Rstar hR D.bounded hRΩ
    p γ a hγR haR hne (sourceSmoothTestOn Ropen φ)
  filter_upwards with x
  exact congrArg (fun F : Lp ℝ 2 (domainMeasure D.carrier) ↦ F x) heq

 theorem boundaryJoinedTestForcing_apply (φ : SmoothTest Ropen) (x : Space (m+1)) :
    forcing φ x = -∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient (φ : Space (m+1) → ℝ) y) i) x :=
  by
    simpa only [boundaryJoinedTestForcing,regularDJTestForcing,sourceSmoothTestOn,uniformTestFlux] using
      (uniformTestForcing_apply Rstar hR p γ a hγR haR hne (sourceSmoothTestOn Ropen φ) x)

end WeightedCalderon.SuperquadraticSource
