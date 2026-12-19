module

public import NativeDistributionReadingUniqueness
public import SmoothPoissonResidual

/-! True subtraction and restriction of actual smooth native distribution readings and actual L2 source values. All AE/function-distribution identities are proved with the original restricted measure. Codex AI. -/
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

theorem native_distribution_subtract_L2_smooth_reading
    (Ω O : Opens E) (hOΩ : O ≤ Ω) (T : 𝓓'(Ω,ℝ))
    (B : DerivLp n 2 (Ω : Set E)) (u v : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (O : Set E))
    (hv : ContDiffOn ℝ ∞ v (Ω : Set E))
    (hT : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤)
    (hB : v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] (B : E → ℝ)) :
    (T - Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O (u-v) (volume.restrict (O : Set E)) ⊤ := by
  have hB' : (B : E → ℝ) =ᵐ[(volume.restrict (Ω : Set E)).restrict (Ω : Set E)] v := by
    simpa only [Measure.restrict_restrict Ω.isOpen.measurableSet,inter_self,
      SobolevSpace.domainMeasure] using hB.symm
  have he : Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤ =
      Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤ :=
    Distribution.ofFun_congr_ae hB'
  have hvli : LocallyIntegrableOn v (Ω : Set E) (volume.restrict (Ω : Set E)) := hv.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hvOli : LocallyIntegrableOn v (O : Set E) (volume.restrict (O : Set E)) := (hv.mono hOΩ).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have huli : LocallyIntegrableOn u (O : Set E) (volume.restrict (O : Set E)) := hu.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hsub : Distribution.ofFun O (u-v) (volume.restrict (O : Set E)) ⊤ =
      Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ -
      Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ := by
    change Distribution.ofFun O (u + -v) (volume.restrict (O : Set E)) ⊤ = _
    rw [Distribution.ofFun_add huli hvOli.neg,Distribution.ofFun_neg]
    rfl
  ext ψ
  have hread := congrArg (fun R : 𝓓'(O,ℝ) => R ψ) hT
  have hvread := congrArg (fun R : 𝓓'(O,ℝ) => R ψ)
    (native_ofFun_restrict O Ω hOΩ v hvli)
  change T (TestFunction.monoCLM ℝ ψ) -
    Distribution.ofFun Ω (B : E → ℝ) (volume.restrict (Ω : Set E)) ⊤ (TestFunction.monoCLM ℝ ψ) = _
  have hbact := congrArg (fun R : 𝓓'(Ω,ℝ) => R (TestFunction.monoCLM ℝ ψ)) he
  change T (TestFunction.monoCLM ℝ ψ) =
    Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ψ at hread
  change Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤ (TestFunction.monoCLM ℝ ψ) =
    Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ at hvread
  have hsubs := congrArg (fun R : 𝓓'(O,ℝ) => R ψ) hsub
  change Distribution.ofFun O (u-v) (volume.restrict (O : Set E)) ⊤ ψ =
    Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ψ -
    Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ at hsubs
  exact (congrArg₂ (·-·) hread (hbact.trans hvread)).trans hsubs.symm

end WeightedCalderon.DistributionRegularity
end
