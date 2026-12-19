module
public import NativeDistributionLocality
public import NativeDistributionRestriction
public import NativeMetricSourceFamily

/-! Global readings of the SAME constructed native Green source potentials.
Actual distribution locality upgrades the existing local readings to one
global reading and a literal tensor action. No global-reading, integral or
density certificate is assumed. Mathlib LF linearity/function-distributions
and the attributed actual native source potentials are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory CalderonN
open scoped ContDiff Distributions ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeDistribution_eq_of_locally_eq
    (S : Opens E) (T1 T2 : 𝓓'(S,ℝ))
    (hlocal : ∀ x ∈ (S : Set E), ∃ (O : Opens E) (hOS : O ≤ S),
      x ∈ (O : Set E) ∧
      T1.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      T2.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ))) :
    T1=T2 := by
  apply sub_eq_zero.mp
  apply nativeDistribution_eq_zero_of_locally_zero S (T1-T2)
  intro x hx
  obtain ⟨O,hOS,hxO,he⟩ := hlocal x hx
  refine ⟨O,hOS,hxO,?_⟩
  intro φ
  have hh := congrArg (fun D : 𝓓'(O,ℝ) => D φ) he
  change T1 (enlargeNativeTest hOS φ)-T2 (enlargeNativeTest hOS φ)=0
  rw [enlargeNativeTest_eq_monoCLM hOS]
  exact sub_eq_zero.mpr hh

theorem nativeMetricGreenSourcePotential_global_reading
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) :
    nativeTensorProjection S S T f =
      Distribution.ofFun S
        (fun x => chartVolume g x*nativeMetricGreenSourcePotential hn S g hg T hT f x)
        (volume.restrict (S : Set E)) ⊤ := by
  let u := nativeMetricGreenSourcePotential hn S g hg T hT f
  have hu : ContDiffOn ℝ ∞ u (S : Set E) :=
    nativeMetricGreenSourcePotential_smooth hn S g hg T hT f
  have hli : LocallyIntegrableOn (fun x => chartVolume g x*u x)
      (S : Set E) (volume.restrict (S : Set E)) :=
    ((contDiffOn_metric_volume hg).mul hu).continuousOn.locallyIntegrableOn
      S.isOpen.measurableSet
  apply nativeDistribution_eq_of_locally_eq S
  intro q hq
  obtain ⟨O,hqO,hOS,hr⟩ := nativeMetricGreenSourcePotential_reading hn S g hg T hT f q hq
  exact ⟨O,hOS,hqO,hr.trans (native_ofFun_restrict O S hOS _ hli).symm⟩

theorem nativeMetricGreenSourcePotential_tensor_pairing
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (φ f : 𝓓(S,ℝ)) :
    T (nativeTensorTest S S φ f) =
      ∫ x,φ x*(chartVolume g x*nativeMetricGreenSourcePotential hn S g hg T hT f x)
        ∂volume.restrict (S : Set E) := by
  have hli : LocallyIntegrableOn
      (fun x => chartVolume g x*nativeMetricGreenSourcePotential hn S g hg T hT f x)
      (S : Set E) (volume.restrict (S : Set E)) :=
    ((contDiffOn_metric_volume hg).mul
      (nativeMetricGreenSourcePotential_smooth hn S g hg T hT f)).continuousOn.locallyIntegrableOn
        S.isOpen.measurableSet
  have he := congrArg (fun D : 𝓓'(S,ℝ) => D φ)
    (nativeMetricGreenSourcePotential_global_reading hn S g hg T hT f)
  rw [Distribution.ofFun_apply hli] at he
  exact he

end WeightedCalderon.DistributionRegularity
