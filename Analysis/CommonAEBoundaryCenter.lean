module

public import CappedBoundaryBarrierCalculus
public import Mathlib.Topology.Bases

/-!
# One true almost-everywhere set for every continuous boundary center

Independent AE estimates for uncountably many centers cannot be combined
by an uncountable intersection.  A genuine countable dense sequence and
closedness of the parameter inequality give ONE actual AE set containing
every center estimate.  The local-distance form permits later substitution
of the actual boundary projection depending on the spatial point.
Author: Codex AI.  Reuse: Mathlib separability/dense
sequence, countable AE intersection and closure/order/continuity proofs.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {X P : Type*} [MeasurableSpace X] [TopologicalSpace P] [SeparableSpace P]

theorem ae_forall_parameter_of_closed_parameter
    (μ : Measure X) (R : P → X → Prop)
    (hclosed : ∀ x,IsClosed {q : P | R q x})
    (hR : ∀ q : P,∀ᵐ x ∂μ,R q x) :
    ∀ᵐ x ∂μ,∀ q : P,R q x := by
  classical
  by_cases hP : Nonempty P
  · letI := hP
    obtain ⟨s,hs⟩ := exists_dense_seq P
    have hcount : ∀ᵐ x ∂μ,∀ j : ℕ,R (s j) x := ae_all_iff.mpr (fun j => hR (s j))
    filter_upwards [hcount] with x hx q
    have hrange : Set.range s ⊆ {q : P | R q x} := by
      rintro q ⟨j,rfl⟩
      exact hx j
    exact closure_minimal hrange (hclosed x) (by rw [hs.closure_range];exact mem_univ q)
  · exact Eventually.of_forall (fun _ q => (hP ⟨q⟩).elim)

theorem local_boundary_size_bound_common_ae
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (center : P → E) (hcenter : Continuous center)
    (U f : E → ℝ) (C r : ℝ)
    (hbound : ∀ q : P,∀ᵐ x ∂μ,dist x (center q) < r → |U x-f x| ≤ C*dist x (center q)) :
    ∀ᵐ x ∂μ,∀ q : P,dist x (center q) < r → |U x-f x| ≤ C*dist x (center q) := by
  let R : P → E → Prop := fun q x => r ≤ dist x (center q) ∨ |U x-f x| ≤ C*dist x (center q)
  have hclosed (x : E) : IsClosed {q : P | R q x} :=
    (isClosed_le continuous_const (continuous_const.dist hcenter)).union
      (isClosed_le continuous_const (continuous_const.mul (continuous_const.dist hcenter)))
  have hR : ∀ q : P,∀ᵐ x ∂μ,R q x := by
    intro q
    filter_upwards [hbound q] with x hx
    by_cases hdist : dist x (center q) < r
    · exact Or.inr (hx hdist)
    · exact Or.inl (le_of_not_gt hdist)
  filter_upwards [ae_forall_parameter_of_closed_parameter μ R hclosed hR] with x hx q hdist
  rcases hx q with hfar | hnear
  · exact (not_lt_of_ge hfar hdist).elim
  · exact hnear

end WeightedCalderon.CriticalRegularity
