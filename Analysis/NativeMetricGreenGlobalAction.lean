module
public import NativeMetricGreenGlobalReading

/-! Literal whole-space tensor action of the SAME genuine Green source.
Actual compact support removes the restricted measure. Codex AI; attributed
native global reading and Mathlib set-integral calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenSourcePotential_tensor_pairing_global
    (hn : 0<n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (φ f : 𝓓(S,ℝ)) :
    T (nativeTensorTest S S φ f) =
      ∫ x,φ x*(chartVolume g x*nativeMetricGreenSourcePotential hn S g hg T hT f x) := by
  rw [nativeMetricGreenSourcePotential_tensor_pairing hn S g hg T hT φ f]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))
  rw [hz,zero_mul]

end WeightedCalderon.DistributionRegularity
