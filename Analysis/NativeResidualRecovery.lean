module

public import NativeResidualReadings

/-! True recovery of a SAME native distribution from its actual harmonic residual reading and actual L2 source reading, under genuine restriction. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace.GraphSpace
open scoped ENNReal ContDiff Distributions Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_distribution_recover_from_residual_L2_reading
    (Ω O : Opens E) (hOΩ : O ≤ Ω) (T : 𝓓'(Ω,ℝ))
    (B : DerivLp n 2 (Ω : Set E)) (u v : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (O : Set E))
    (hv : ContDiffOn ℝ ∞ v (Ω : Set E))
    (hR : (T - Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤)
    (hB : v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] (B : E → ℝ)) :
    T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O (u+v) (volume.restrict (O : Set E)) ⊤ := by
  have hB' : (B : E → ℝ) =ᵐ[(volume.restrict (Ω : Set E)).restrict (Ω : Set E)] v := by
    simpa only [Measure.restrict_restrict Ω.isOpen.measurableSet,inter_self,
      SobolevSpace.domainMeasure] using hB.symm
  have he : Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤ =
      Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤ := Distribution.ofFun_congr_ae hB'
  have hvli : LocallyIntegrableOn v (Ω : Set E) (volume.restrict (Ω : Set E)) :=
    hv.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hvOli : LocallyIntegrableOn v (O : Set E) (volume.restrict (O : Set E)) :=
    (hv.mono hOΩ).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have huli : LocallyIntegrableOn u (O : Set E) (volume.restrict (O : Set E)) :=
    hu.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  rw [Distribution.ofFun_add huli hvOli]
  ext ψ
  have hr := congrArg (fun R : 𝓓'(O,ℝ) => R ψ) hR
  have hvread := congrArg (fun R : 𝓓'(O,ℝ) => R ψ) (native_ofFun_restrict O Ω hOΩ v hvli)
  change T (TestFunction.monoCLM ℝ ψ) -
    Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤ (TestFunction.monoCLM ℝ ψ) =
    Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ψ at hr
  change Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤ (TestFunction.monoCLM ℝ ψ) =
    Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ at hvread
  rw [he,hvread] at hr
  change T (TestFunction.monoCLM ℝ ψ) =
    Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ψ +
    Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ
  exact eq_add_of_sub_eq hr

end WeightedCalderon.DistributionRegularity
end
