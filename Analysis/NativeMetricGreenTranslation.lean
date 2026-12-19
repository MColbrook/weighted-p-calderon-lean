module

public import NativeMetricGreenTranslationLaws
public import NativeMetricGreenTranslationReading

/-! Full original native Green translation, in both genuine distributional equations and the exact off-diagonal metric-density reading for one constructed distribution. The same physical center translates both variables, and every Jacobian is one. Codex AI, adapting the independently checked and attributed dilation construction. -/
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

theorem native_metric_green_translation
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
    (a : E) :
    let Sd := nativeTranslatedDomain S a
    let gd := nativeTranslatedMetric g a
    let Td := nativeTranslatedProductDistribution S T a
    let Gd := nativeTranslatedGreen G a
    let hgd : SmoothMetric (Sd : Set E) gd := smoothMetric_nativeTranslated hg a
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
  exact ⟨native_translated_green_offDiagonal_smooth S a G hG,
    nativeTranslatedProductDistribution_symmetry S T hSym a,
    native_translated_metric_green_first_law (by omega) S g hg T hT a,
    native_translated_metric_green_second_law (by omega) S g hg T hT hSym a,
    native_translated_metric_green_offDiagonal_reading S g hg T G hG hToff a⟩

end WeightedCalderon.DistributionRegularity
end
