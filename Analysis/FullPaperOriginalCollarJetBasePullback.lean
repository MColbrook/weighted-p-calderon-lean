module
public import FullPaperOriginalCollarJetEquivalence
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {D : SmoothBoundedDomain (m+1)} {g₁ g₂ : MatrixField (m+1)}

theorem originalCollarExteriorJetEquiv_base_ae
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂)
    (u : (exteriorJetSpace ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1))))).toSubmodule) :
    hkBase (exteriorJetReadout ⟨c.exterior.source,c.exterior.open_source⟩ c.source_atlas
      (frontier (c.enlarged₁.carrier : Set (Space (m+1)))) (originalCollarExteriorJetEquiv c u))
      =ᵐ[domainMeasure ⟨c.exterior.source,c.exterior.open_source⟩]
    fun x => hkBase (exteriorJetReadout ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1)))) u) (c.exterior x) := by
  have hNative := originalCollarExteriorJetEquiv_native_readout c u
  have hBase := boundedW1pPullbackCLM_base_ae
    (c.exterior_smooth.of_le (by simp)) (c.inverse_exterior_smooth.of_le (by simp))
    c.target_bounded (toNativeHk (exteriorJetReadout
      ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1)))) u))
  simpa only [hkBase_eq_native,hNative] using! hBase
end PalomarPaper
