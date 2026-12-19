module

public import NativeMetricGreenDifferenceAnnulus

/-! Canonical two-domain source correction. The smaller-domain function,
its smoothness and its Poisson equation are constructed from the SECOND
actual native distribution, on every genuine compact product test.
This discharges the function/PDE inputs of the generic annular correction.
No source/inverse/regularity certificate or pole-column integrability input.
Codex AI, reusing the attributed actual native source family. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_canonical_source_correction
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (B : Opens E) (hBS : B ≤ S) (hgB : SmoothMetric (B : Set E) g)
    (TB : 𝓓'(nativeProductDomain B B,ℝ))
    (hTB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),
      TB (nativeFirstVariableMetricNegativeTestCLM hn B B g hgB Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (B : Set E))
    (χ f : 𝓓(B,ℝ))
    {U : Set E} (hU : IsOpen U) (hUB : U ⊆ (B : Set E))
    (hχ : EqOn (fun x => χ x) (fun _ => 1) U)
    (q : E) (hq : q ∈ U) :
    let uB := nativeMetricGreenSourcePotential hn B g hgB TB hTB f
    let huB := nativeMetricGreenSourcePotential_smooth hn B g hgB TB hTB f
    let R := nativeMetricGreenDifferenceResidual hn S g hg B hBS uB huB χ f
    Integrable (fun z => G (q,z)*R z*chartVolume g z) ∧
      nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest hBS f) q-uB q =
        -(∫ z,G (q,z)*R z*chartVolume g z) := by
  dsimp only
  exact nativeMetricGreenDifference_annular_source_correction
    hn S g hg T hT hSym G hG hToff B hBS
    (nativeMetricGreenSourcePotential hn B g hgB TB hTB f)
    (nativeMetricGreenSourcePotential_smooth hn B g hgB TB hTB f)
    χ f hU hUB hχ
    (nativeMetricGreenSourcePotential_poisson hn B g hgB TB hTB f) q hq

end WeightedCalderon.DistributionRegularity
end
