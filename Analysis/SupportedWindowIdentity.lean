module

public import PhysicalSourceCoherence

/-! True recovery of a globally supported L2 source from its local
restriction, and exact transfer of an integrable supported product from
a window to the physical domain. These are actual measure identities.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem sourceExtension_restrict_of_support {n : ℕ}
    (Ω U : Set (Space n)) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (F : DerivLp n 2 Ω)
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, x ∉ U → F x = 0) :
    sourceExtension Ω U hU (restrictDerivLp hUΩ F) = F := by
  have hinside : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,
      x ∈ U → restrictDerivLp hUΩ F x = F x := by
    apply (ae_restrict_iff' hU).mp
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_restrict hU,inter_eq_left.mpr hUΩ]
      using! restrictDerivLp_apply_ae hUΩ F
  apply Lp.ext
  filter_upwards [sourceExtension_ae Ω U hU (restrictDerivLp hUΩ F),hinside,hF] with x hx hi hz
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU,hi hxU]
  · rw [indicator_of_notMem hxU,hz hxU]

 theorem supported_integral_from_window {n : ℕ}
    (Ω U : Set (Space n)) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (f : Space n → ℝ)
    (hzero : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, x ∉ U → f x = 0)
    (hint : Integrable f (SobolevSpace.domainMeasure n U)) :
    Integrable f (SobolevSpace.domainMeasure n Ω) ∧
      (∫ x, f x ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x, f x ∂SobolevSpace.domainMeasure n U := by
  classical
  have hμ : (SobolevSpace.domainMeasure n Ω).restrict U = SobolevSpace.domainMeasure n U := by
    rw [SobolevSpace.domainMeasure,Measure.restrict_restrict hU,inter_eq_left.mpr hUΩ]
  have hfi : IntegrableOn f U (SobolevSpace.domainMeasure n Ω) := by
    change Integrable f ((SobolevSpace.domainMeasure n Ω).restrict U)
    rw [hμ]
    exact hint
  have hind : U.indicator f =ᵐ[SobolevSpace.domainMeasure n Ω] f := by
    filter_upwards [hzero] with x hx
    by_cases hxU : x ∈ U
    · exact indicator_of_mem hxU f
    · rw [indicator_of_notMem hxU,hx hxU]
  refine ⟨((integrable_indicator_iff hU).mpr hfi).congr hind,?_⟩
  calc
    _ = ∫ x, U.indicator f x ∂SobolevSpace.domainMeasure n Ω := (integral_congr_ae hind).symm
    _ = ∫ x in U, f x ∂SobolevSpace.domainMeasure n Ω := integral_indicator hU
    _ = _ := by rw [hμ]

end WeightedCalderon.GreenSource
end
