module
public import NativeGreenLocalMetricExtension
public import BareGreenGraphLocalMetricExtension

/-! Concrete manuscript Theorem 5.1 candidate from original symmetric native
DISTRIBUTION Green data, literal smooth graph q near zero, and actual common
harmonic coordinates. Finite poles, Hessian frame and analytic continuation
are derived internally. This file is separate from the canonical contract.
Codex AI; root actual graph geometry reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter Metric
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem native_local_metric_continuation
    (hn : 3 ≤ m+1)
    (S : Opens Y) (g₁ : MetricField (m+1)) (hg₁ : SmoothMetric (S : Set Y) g₁)
    (T₁ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₁ hg₁ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₁ x ∂volume.restrict (S : Set Y))
    (hSym₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₁ Ψ = T₁ (nativeProductTestSwap S S Ψ))
    (G₁ : Y × Y → ℝ) (hG₁ : ContDiffOn ℝ ∞ G₁ (OffDiagonal (S : Set Y)))
    (hToff₁ : T₁.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₁ z.1*G₁ z*chartVolume g₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)
    (g₂ : MetricField (m+1)) (hg₂ : SmoothMetric (S : Set Y) g₂)
    (T₂ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₂ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₂ hg₂ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₂ x ∂volume.restrict (S : Set Y))
    (hSym₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₂ Ψ = T₂ (nativeProductTestSwap S S Ψ))
    (G₂ : Y × Y → ℝ) (hG₂ : ContDiffOn ℝ ∞ G₂ (OffDiagonal (S : Set Y)))
    (hToff₂ : T₂.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₂ z.1*G₂ z*chartVolume g₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)
    {W : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    {N : Set Y} (hN : IsOpen N) (h0N : (0 : Y) ∈ N) (hNS : N ⊆ (S : Set Y))
    {Q : Set (CalderonN.X m)} (hQ : IsOpen Q) (h0Q : (0 : CalderonN.X m) ∈ Q)
    (q : CalderonN.X m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hCoord₁ : HarmonicCoordinates (S : Set Y) g₁)
    (hCoord₂ : HarmonicCoordinates (S : Set Y) g₂)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ r > 0, ball (0 : Y) r ⊆ (S : Set Y) ∧ EqOn g₁ g₂ (ball 0 r) := by
  exact native_green_local_metric_extension_common_harmonic hn
    S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
    g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂ hW hWS
    (containsSmoothSide_of_literal_graph hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown)
    hCoord₁ hCoord₂ hMetric hGreen

end WeightedCalderon.DistributionRegularity
end
