module

public import BoundaryJoinedCanonical
public import CompactBackgroundBounds

/-! Actual fixed background bounds for the superquadratic source construction
are derived from the manuscript's original smooth positive weight and
continuity of the fixed field on the actual compact closure. The selected
constants and all measurability/Lp facts are chosen BEFORE the boundary
patch, support, or source. These are constructed numerical data, not
assumed PDE or source conclusions. Continuity of an arbitrary nonlinear
background is not established by this file.
Author: Codex AI. The compactness argument follows
Codex AI's ContinuousBoundaryJoinedSource, retaining
attribution to Mathlib and the earlier actual compact-background proofs. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology ContDiff

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

structure ContinuousSourceBounds (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1)) where
  lower : ℝ
  upper : ℝ
  radius : ℝ
  lower_pos : 0 < lower
  upper_nonneg : 0 ≤ upper
  radius_pos : 0 < radius
  weight_measurable : AEStronglyMeasurable γ (domainMeasure D.carrier)
  field_measurable : AEStronglyMeasurable a (domainMeasure D.carrier)
  weight_nonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x
  weight_upper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ upper
  field_memLp : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)
  weight_lower_point : ∀ x ∈ D.carrier, lower ≤ γ x
  weight_upper_point : ∀ x ∈ D.carrier, γ x ≤ upper
  field_upper_point : ∀ x ∈ D.carrier, ‖a x‖ ≤ radius

 theorem continuousSourceBounds_nonempty
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    Nonempty (ContinuousSourceBounds D p γ a) := by
  obtain ⟨c,hc,hclo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C,hC,hChi⟩ := hγ.bounded_on_closure D
  obtain ⟨N₀,hN₀⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn ha
  let N := |N₀|+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hγm := hγ.aestronglyMeasurable
  have ham := continuousOn_closure_gradient_aestronglyMeasurable D a ha
  have haLp := continuousOn_closure_gradient_memLp D a ha (ENNReal.ofReal p)
  have hlo (x : Space (m+1)) (hx : x ∈ D.carrier) : c ≤ γ x := hclo x (subset_closure hx)
  have hhi (x : Space (m+1)) (hx : x ∈ D.carrier) : γ x ≤ C :=
    (le_abs_self (γ x)).trans (hChi x (subset_closure hx))
  have haPoint (x : Space (m+1)) (hx : x ∈ D.carrier) : ‖a x‖ ≤ N :=
    (hN₀ x (subset_closure hx)).trans ((le_abs_self N₀).trans (by dsimp [N]; linarith))
  have hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (lt_of_lt_of_le hc (hlo x hx)).le
  have hγupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hhi x hx
  exact ⟨⟨c,C,N,hc,hC,hN,hγm,ham,hγnonneg,hγupper,haLp,hlo,hhi,haPoint⟩⟩

/-- Actual numerical data fixed before any boundary patch, support or source. -/
 def actualContinuousSourceBounds
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    ContinuousSourceBounds D p γ a :=
  Classical.choice (continuousSourceBounds_nonempty D p γ a hγ ha)

end WeightedCalderon.SuperquadraticSource
