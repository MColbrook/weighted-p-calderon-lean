module

public import WeightedProjectedResidual
public import NativeMetricGreenProjection

/-! DERIVE the true density-normalized projected matrix forcing from the actual full product metric Green equation and genuine local coefficient germs. Only the x test is divided by rho; the source is rho*f. No matrix-forcing certificate is supplied. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN CalderonN.Elliptic
open scoped ENNReal ContDiff Distributions Topology Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_metric_green_projected_matrix_forcing
    (hn : 0 < n) (S Ω : Opens E) (hΩS : Ω ≤ S) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hbg : ∀ x ∈ (Ω : Set E), ∀ i j,
      a i j =ᶠ[nhds x] (fun y => divergenceCoeff g y i j))
    (f : 𝓓(S,ℝ)) (φ : 𝓓(Ω,ℝ)) :
    restrictedMultipliedTensorProjection hn S S Ω K
      (fun x => (chartVolume g x)⁻¹)
      (((contDiffOn_metric_volume hg).inv (metricDensity_nonzero S g hg)).mono hΩS) f
      (matrixTestOperator a ha Ω φ) =
      ∫ x, (f x*chartVolume g x)*φ x ∂volume.restrict (Ω : Set E) := by
  let w := fun x => (chartVolume g x)⁻¹
  have hw : ContDiffOn ℝ ∞ w (S : Set E) :=
    (contDiffOn_metric_volume hg).inv (metricDensity_nonzero S g hg)
  have he : localNativeTestMultiplier hn S w hw
      (enlargeNativeTest hΩS (matrixTestOperator a ha Ω φ)) =
      nativeMetricNegativeTestCLM hn S g hg (enlargeNativeTest hΩS φ) := by
    rw [← localMatrixTestOperator_extension S Ω hΩS
      (fun i j x => divergenceCoeff g x i j) a (contDiffOn_divergenceCoeff hg)
      (fun i j x hx => divergenceCoeff_symm hg hx i j) ha hbg φ]
    rw [← nativeLocalMatrixOperatorCLM_eq_test hn S
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg)
      (fun i j x hx => divergenceCoeff_symm hg hx i j)]
    rfl
  change nativeTensorProjection S S K f
    (TestFunction.monoCLM ℝ (localNativeTestMultiplier hn Ω w (hw.mono hΩS)
      (matrixTestOperator a ha Ω φ))) = _
  rw [← enlargeNativeTest_eq_monoCLM hΩS,
    ← localNativeTestMultiplier_restrict hn Ω S hΩS w hw,
    he,nativeTensorProjection_metric_green_source hn S g hg K hK f]
  change (∫ x, (chartVolume g x*f x)*φ x ∂volume.restrict (S : Set E)) = _
  simpa only [mul_comm,mul_left_comm,mul_assoc] using
    native_compact_test_pairing_restrict Ω S hΩS
      (fun x => chartVolume g x*f x) φ

end WeightedCalderon.DistributionRegularity
end
