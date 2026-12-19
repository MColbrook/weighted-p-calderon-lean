
module
public import NativeMetricGreenAnnularTest
public import Proof.CalderonN.EllipticCalculus
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic

/-! Actual separated negative-test Green pairing from the genuine native compact inverse and off-source integral reading. No column L1 across the pole. Codex AI; own attributed native Green/source foundations and Mathlib Apache-2.0 compact integration reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)


theorem native_metric_green_annular_compact_function_pairing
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
    (q : E) (hq : q ∈ (S : Set E))


    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ (S : Set E))
    (hsep : q ∉ tsupport (laplace g φ)) :
    Integrable (fun x => G (x,q)*(-laplace g φ x)*chartVolume g x) ∧
      (∫ x in (S : Set E),G (x,q)*(-laplace g φ x)*chartVolume g x) = φ q := by
  let f : 𝓓(S,ℝ) := ⟨φ,hφ,hφc,hφS⟩
  have he : Function.support
      (nativeMetricNegativeTestCLM hn S g hg f : E → ℝ) =
      Function.support (laplace g φ) := by
    ext x
    change (nativeMetricNegativeTestCLM hn S g hg f x) ≠ 0 ↔ laplace g φ x ≠ 0
    rw [nativeMetricNegativeTestCLM_apply]
    change -laplace g φ x ≠ 0 ↔ laplace g φ x ≠ 0
    exact neg_ne_zero
  have hs : q ∉ tsupport
      (nativeMetricNegativeTestCLM hn S g hg f : E → ℝ) := by
    change q ∉ closure (Function.support
      (nativeMetricNegativeTestCLM hn S g hg f : E → ℝ))
    rw [he]
    exact hsep
  exact native_metric_green_annular_negative_test_pairing
    hn S g hg T hT hSym G hG hToff q hq f hs

end WeightedCalderon.DistributionRegularity
end
