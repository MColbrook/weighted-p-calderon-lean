module
public import NativeDistributionReadingUniqueness
import Mathlib.Tactic

/-! Continuous native function-distribution readings are unique pointwise on an
open set. This uses genuine local integrability, ofFun injectivity and full
support of Lebesgue volume; no smoothness of a rough-source readout is assumed.
New assembly: Codex AI; attributed Mathlib Apache-2.0 tools. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_continuous_function_distribution_injective
    (O : Opens E) (f g : E → ℝ)
    (hf : ContinuousOn f (O : Set E)) (hg : ContinuousOn g (O : Set E))
    (he : Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ =
      Distribution.ofFun O g (volume.restrict (O : Set E)) ⊤) :
    EqOn f g (O : Set E) := by
  have hfi : LocallyIntegrableOn f (O : Set E) (volume.restrict (O : Set E)) :=
    hf.locallyIntegrableOn O.isOpen.measurableSet
  have hgi : LocallyIntegrableOn g (O : Set E) (volume.restrict (O : Set E)) :=
    hg.locallyIntegrableOn O.isOpen.measurableSet
  have hae := Distribution.ofFun_injective hfi hgi he
  have hae' : f =ᵐ[volume.restrict (O : Set E)] g := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet,inter_self] using hae
  exact Measure.eqOn_open_of_ae_eq hae' O.isOpen hf hg

end WeightedCalderon.DistributionRegularity
