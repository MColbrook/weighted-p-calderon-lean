module
public import PairedPhysicalSourceReadings
public import CompactExteriorSourceReadout
/-! True local continuous readings survive the actual H1 restriction.
Conditional AE readings are proved from the intersection of the two actual
open rooms, with no boundary evaluation of an Lp equivalence class.
Codex AI; native graph restriction and Mathlib
measure-restriction identities reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_local_reading_of_restricted_H1
    (D : SmoothBoundedDomain (m+1)) (O V : Opens (X (m+1)))
    (hOD : O≤D.carrier) (u : H1SpaceOn (m+1) (D.carrier : Set (X (m+1))))
    (f : X (m+1)→ℝ)
    (hRead : f=ᵐ[volume.restrict (V : Set (X (m+1)))] baseRepresentative u) :
    ∀ᵐ x ∂volume.restrict (O : Set (X (m+1))),x∈(V : Set (X (m+1))) →
      f x=baseRepresentative (restrictCLM O.isOpen.measurableSet hOD u) x := by
  have hLocal : f=ᵐ[(volume.restrict (O : Set (X (m+1)))).restrict
      (V : Set (X (m+1)))] baseRepresentative u := by
    rw [Measure.restrict_restrict V.isOpen.measurableSet]
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left hRead
  have hConditional := (ae_restrict_iff' V.isOpen.measurableSet).mp hLocal
  have hRestriction := restrictCLM_apply_ae O.isOpen.measurableSet hOD u
    (baseIndex (m+1) 1)
  filter_upwards [hConditional,hRestriction] with x hx hr
  intro hxV
  exact (hx hxV).trans hr.symm

end WeightedCalderon.PhysicalExterior
