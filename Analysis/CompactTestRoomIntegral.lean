module
public import ActualLocalizedMetricTestSources
/-! The integral of the SAME compact test does not depend on its chosen open
source room. This is the actual support/zero-extension identity for arbitrary
multipliers, before any change of physical coordinates.
Codex AI; native compact-test restriction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
variable {n : ℕ}
theorem actual_equal_compact_test_integrals_on_rooms
    (O U : Opens (X n)) (φ : SmoothTest O) (ψ : SmoothTest U)
    (hValues : ∀ x,φ x=ψ x) (w : X n→ℝ) :
    (∫ x,φ x*w x ∂volume.restrict (O : Set (X n)))=
      ∫ x,ψ x*w x ∂volume.restrict (U : Set (X n)) := by
  calc
    _ = ∫ x,φ x*w x ∂volume.restrict (univ : Set (X n)) :=
      (native_compact_test_pairing_restrict O ⊤ le_top w φ).symm
    _ = ∫ x,ψ x*w x ∂volume.restrict (univ : Set (X n)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => congrArg (fun t => t*w x) (hValues x))
    _ = _ := native_compact_test_pairing_restrict U ⊤ le_top w ψ
end WeightedCalderon.PhysicalExterior
