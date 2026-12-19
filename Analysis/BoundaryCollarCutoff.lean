module

public import FractionalTraceOperator
public import SourceExtension

/-!
# Actual smooth ambient cutoffs in a regular boundary collar

Smooth separation of a compact set and an open set constructs the ambient
cutoff; collar bounds are imposed only inside the actual domain. For an
ambient smooth boundary restriction, the constructed collar extension has
exactly the same physical boundary multiplier. If the collar covers the
whole boundary, the constructed multiplier is the identity on the genuine
physical H^(1/2) space.

The smooth cutoff theorem is reused with attribution from SourceExtension
and EllipticPDE, immutable pin 216a5e796a8296878a5fe70b9bb4cfa4d0ea6538.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalBoundaryCutoff_eq_of_eqOn_frontier
    (D : SmoothBoundedDomain (m + 1)) (χ η : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (heq : EqOn χ η (frontier (D.carrier : Set (Space (m + 1))))) :
    physicalBoundaryCutoff D χ hχ hχc = physicalBoundaryCutoff D η hη hηc := by
  apply ContinuousLinearMap.ext
  intro F
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryCutoff_value, physicalBoundaryCutoff_value]
  apply Lp.ext
  have hfrontier : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m + 1))),
      x ∈ frontier (D.carrier : Set (Space (m + 1))) := by
    simpa only [surfaceMeasure, Nat.add_sub_cancel] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        (s := frontier (D.carrier : Set (Space (m + 1))))) isClosed_frontier.measurableSet
  filter_upwards [hfrontier,
    compactSurfaceMultiplier_apply_ae D χ hχ.continuous hχc (physicalBoundaryValueTwo D F),
    compactSurfaceMultiplier_apply_ae D η hη.continuous hηc (physicalBoundaryValueTwo D F)] with x hx hχx hηx
  exact hχx.trans ((congrArg (fun z => z * physicalBoundaryValueTwo D F x) (heq hx)).trans hηx.symm)

theorem physicalBoundaryCutoff_eq_id_of_one_on_frontier
    (D : SmoothBoundedDomain (m + 1)) (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (Space (m + 1))))) :
    physicalBoundaryCutoff D χ hχ hχc = ContinuousLinearMap.id ℝ (BoundaryData D 2) := by
  apply ContinuousLinearMap.ext
  intro F
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryCutoff_value]
  apply Lp.ext
  have hfrontier : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m + 1))),
      x ∈ frontier (D.carrier : Set (Space (m + 1))) := by
    simpa only [surfaceMeasure, Nat.add_sub_cancel] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        (s := frontier (D.carrier : Set (Space (m + 1))))) isClosed_frontier.measurableSet
  filter_upwards [hfrontier,
    compactSurfaceMultiplier_apply_ae D χ hχ.continuous hχc (physicalBoundaryValueTwo D F)] with x hx hχx
  exact hχx.trans (by rw [hone hx, one_mul]; rfl)

theorem exists_regular_collar_extension_of_ambient_cutoff
    (D : SmoothBoundedDomain (m + 1)) (O : Set (Space (m + 1))) (hO : IsOpen O)
    (η : Space (m + 1) → ℝ)
    (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hboundarySupport : tsupport η ∩ frontier (D.carrier : Set (Space (m + 1))) ⊆ O)
    (a : Space (m + 1) → Space (m + 1)) (δ : ℝ)
    (hregular : ∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ O, δ ≤ ‖a x‖) :
    ∃ (χ : Space (m + 1) → ℝ)
      (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ O ∧ EqOn χ η (frontier (D.carrier : Set (Space (m + 1)))) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) ∧
      physicalBoundaryCutoff D χ hχ hχc = physicalBoundaryCutoff D η hη hηc := by
  have hK : IsCompact (tsupport η ∩ frontier (D.carrier : Set (Space (m + 1)))) :=
    hηc.inter_right isClosed_frontier
  obtain ⟨ρ, V, hρ, hρc, hρO, hV, hKV, hVO, hρone, hρrange⟩ :=
    Extension.exists_cutoff_one_near_compact _ O hK hO hboundarySupport
  let χ : Space (m + 1) → ℝ := fun x => ρ x * η x
  have hχ := hρ.mul hη
  have hsupp : tsupport χ ⊆ tsupport ρ := by
    apply closure_mono
    intro x hx
    change ρ x ≠ 0
    intro hz
    exact hx (by simp only [χ, hz, zero_mul])
  have hχc : HasCompactSupport χ := hρc.of_isClosed_subset (isClosed_tsupport χ) hsupp
  have heq : EqOn χ η (frontier (D.carrier : Set (Space (m + 1)))) := by
    intro x hx
    dsimp [χ]
    by_cases hηx : η x = 0
    · rw [hηx, mul_zero]
    · rw [hρone (hKV ⟨subset_tsupport η hηx, hx⟩), one_mul]
  refine ⟨χ, hχ, hχc, hsupp.trans hρO, heq, ?_, physicalBoundaryCutoff_eq_of_eqOn_frontier D χ η hχ hχc hη hηc heq⟩
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
  exact hregular x ⟨hx, hρO (hsupp hχx)⟩

theorem exists_whole_boundary_collar_cutoff
    (D : SmoothBoundedDomain (m + 1)) (O : Set (Space (m + 1))) (hO : IsOpen O)
    (hboundary : frontier (D.carrier : Set (Space (m + 1))) ⊆ O)
    (a : Space (m + 1) → Space (m + 1)) (δ : ℝ)
    (hregular : ∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ O, δ ≤ ‖a x‖) :
    ∃ (χ : Space (m + 1) → ℝ)
      (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ O ∧ EqOn χ (fun _ => 1) (frontier (D.carrier : Set (Space (m + 1)))) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) ∧
      physicalBoundaryCutoff D χ hχ hχc = ContinuousLinearMap.id ℝ (BoundaryData D 2) := by
  have hK : IsCompact (frontier (D.carrier : Set (Space (m + 1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨χ, V, hχ, hχc, hχO, hV, hKV, hVO, hχone, hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact _ O hK hO hboundary
  have hone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (Space (m + 1)))) := fun x hx => hχone (hKV hx)
  refine ⟨χ, hχ, hχc, hχO, hone, ?_, physicalBoundaryCutoff_eq_id_of_one_on_frontier D χ hχ hχc hone⟩
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
  exact hregular x ⟨hx, hχO hχx⟩

end WeightedCalderon.WeakProblem

end
