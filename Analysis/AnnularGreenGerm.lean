
module
public import NativeMetricGreenAnnularFunction
public import Proof.CalderonN.EllipticCalculus
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic

/-! Actual separated negative-test Green pairing from the genuine native compact inverse and off-source integral reading. No column L1 across the pole. Codex AI; own attributed native Green/source foundations and Mathlib Apache-2.0 compact integration reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace CalderonN WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Only the off-diagonal smooth/symmetric kernel and its genuine annular test
law. There is NO assertion of function-column integrability across the pole. -/
def AnnularGreenGerm (Ω : Set E) (g : MetricField n) (G : E × E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ G (OffDiagonal Ω) ∧
    (∀ z ∈ OffDiagonal Ω,G z = G (z.2,z.1)) ∧
    ∀ q ∈ Ω,∀ φ : E → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → q ∉ tsupport (laplace g φ) →
      (∫ x in Ω,G (x,q)*(-laplace g φ x)*chartVolume g x) = φ q

theorem AnnularGreenGerm.of_greenGerm {Ω : Set E} {g : MetricField n}
    {G : E × E → ℝ} (hG : GreenGerm Ω g G) : AnnularGreenGerm Ω g G :=
  ⟨hG.1,hG.2.1,fun q hq φ hφ hc hs _ => (hG.2.2 q hq).2 φ hφ hc hs⟩

theorem AnnularGreenGerm.of_native
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
 : AnnularGreenGerm (S : Set E) g G := by
  refine ⟨hG,?_,?_⟩
  · intro z hz
    exact native_metric_green_offDiagonal_symmetry S g hg T hSym G hG hToff z.1 hz.1 z.2 hz.2.1 hz.2.2
  · intro q hq φ hφ hc hs hsep
    exact (native_metric_green_annular_compact_function_pairing hn S g hg T hT hSym G hG hToff q hq φ hφ hc hs hsep).2

end WeightedCalderon.GreenSource
end
