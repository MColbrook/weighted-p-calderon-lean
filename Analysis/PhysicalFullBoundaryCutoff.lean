module
public import BoundaryCollarCutoff
public import PhysicalBoundaryFormLocalization

/-! Actual full-boundary cutoff from compactness and a genuine open
collar. Its real physical H1/2 multiplier is the IDENTITY on EVERY
datum, so localization of an actual boundary form disappears.
No cutoff, trace or boundary-localization certificate is an input to
the constructor. New Codex AI; attributed
smooth separation and actual geometric trace identities reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_physical_full_boundary_cutoff
    (D : SmoothBoundedDomain (m+1)) (U : Set (Space (m+1)))
    (hU : IsOpen U) (hBoundary : frontier (D.carrier : Set (Space (m+1)))⊆U) :
    ∃ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport η.toFun⊆U ∧
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),η.toFun x=1) ∧
      physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport=
        ContinuousLinearMap.id ℝ (BoundaryData D 2) := by
  have hK : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hKV,hVU,hOne,hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact _ U hK hU hBoundary
  let η : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
  have hone : ∀ x∈frontier (D.carrier : Set (Space (m+1))),η.toFun x=1 :=
    fun x hx => hOne (hKV hx)
  exact ⟨η,hχU,hone,physicalBoundaryCutoff_eq_id_of_one_on_frontier D χ hχ hχc hone⟩

theorem physicalBoundaryLocalizeForm_eq_self_of_cutoff_id
    (D : SmoothBoundedDomain (m+1)) (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hη : physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport=
      ContinuousLinearMap.id ℝ (BoundaryData D 2))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2)) :
    physicalBoundaryLocalizeForm D η Q=Q := by
  ext F H
  rw [physicalBoundaryLocalizeForm_apply,hη]
  rfl

end WeightedCalderon.GreenSource
