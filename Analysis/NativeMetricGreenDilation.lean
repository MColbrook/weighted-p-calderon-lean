module

public import NativeMetricGreenDilationLaws
public import NativeMetricGreenDilationReading

/-! Full original-native real Green dilation, with BOTH genuine distributional point-source equations and the exact off-diagonal metric-density reading for ONE same constructed native product distribution. Source dimension n>=2 is retained. This is a dilation identity, not a uniform-Cm or logarithmic singularity estimate. Codex AI; original native, metric, LF and volume proof attribution is retained. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_metric_green_dilation
    (hn : 2 ≤ n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by omega) S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (lam : ℝ) (hlam : 0 < lam) :
    let Sd := nativeDilatedDomain S lam
    let gd := dilatedMetric g lam
    let Td := nativeDilatedProductDistribution S T lam hlam.ne'
    let Gd := dilatedGreen G lam
    let hgd : SmoothMetric (Sd : Set E) gd := smoothMetric_dilated hg lam
    ContDiffOn ℝ ∞ Gd (OffDiagonal (Sd : Set E)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain Sd Sd,ℝ),Td Ψ = Td (nativeProductTestSwap Sd Sd Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain Sd Sd,ℝ),
      Td (nativeFirstVariableMetricNegativeTestCLM (by omega) Sd Sd gd hgd Ψ) =
        ∫ x,Ψ (x,x)*chartVolume gd x ∂volume.restrict (Sd : Set E)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain Sd Sd,ℝ),
      Td (nativeSecondVariableMetricNegativeTest (by omega) Sd gd hgd Ψ) =
        ∫ x,Ψ (x,x)*chartVolume gd x ∂volume.restrict (Sd : Set E)) ∧
    Td.comp (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain Sd,ℝ) →L[ℝ]
        𝓓(nativeProductDomain Sd Sd,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain Sd)
        (fun z : E × E => chartVolume gd z.1*Gd z*chartVolume gd z.2)
        (volume.restrict (nativeOffDiagonalDomain Sd : Set (E × E))) ⊤ := by
  dsimp only
  exact ⟨native_dilated_green_offDiagonal_smooth S lam hlam.ne' G hG,
    nativeDilatedProductDistribution_symmetry S T hSym lam hlam.ne',
    native_dilated_metric_green_first_law (by omega) S g hg T hT lam hlam,
    native_dilated_metric_green_second_law (by omega) S g hg T hT hSym lam hlam,
    native_dilated_metric_green_offDiagonal_reading hn S g hg T G hG hToff lam hlam⟩

end WeightedCalderon.DistributionRegularity
end
