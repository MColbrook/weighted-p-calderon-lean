module
public import NativeMetricGreenLeadingBounds
public import NativeMetricGreenComparisonBoundsDilation
import Mathlib.Tactic

/-! Complete real-native source candidate for manuscript Lemma 5.2
(Local singularity and dilation, TeX2082-2118).
Actual original native data produce joint smooth comparison on arbitrary
relatively compact Bprime inside B, including FULL product distribution equality
across the diagonal. A given Dirichlet Green datum is a valid special case of
the stronger genuine two-Green comparison; no existence certificate is claimed.
The usual singularity includes BOTH the actual n=2 bounded logarithmic remainder
and the EXACT n>=3 metric-quadratic leading coefficient, internally proved.
ONE local room precedes ALL orders of actual joint Frechet derivatives.
The SAME dilated distribution/scalar satisfy BOTH FULL product point-source
laws with exact metric densities/Jacobians, and n>=3 dilated jets are uniformly
bounded on EVERY fixed bounded positive-separation set for each fixed order.
No leading/source/regularity/uniform-bound certificate is a caller premise.

Codex AI. Accepted Root comparison, sharp bounds, normal leading
and native translation retain their separate attribution and reviews. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreen_local_singularity_and_dilation
    (hn : 2 ≤ m+1)
    (S : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (h0 : (0 : E) ∈ (S : Set E))
    (B : Opens E) (hBc : IsCompact (closure (B : Set E)))
    (hBSclos : closure (B : Set E) ⊆ (S : Set E))
    (TB : 𝓓'(nativeProductDomain B B,ℝ))
    (hTB : ∀ psi : 𝓓(nativeProductDomain B B,ℝ),
      TB (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) B B g
        (nativeSubdomain_smoothMetric S B (subset_closure.trans hBSclos) g hg) psi) =
          ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (B : Set E))
    (hSymB : ∀ psi : 𝓓(nativeProductDomain B B,ℝ),
      TB psi = TB (nativeProductTestSwap B B psi))
    (GB : E × E → ℝ) (hGB : ContDiffOn ℝ ∞ GB (OffDiagonal (B : Set E)))
    (hTBoff : TB.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain B,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain B)
        (fun p : E × E => chartVolume g p.1*GB p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain B : Set (E × E))) ⊤)
    (V : Opens E) (hVc : IsCompact (closure (V : Set E)))
    (hVBclos : closure (V : Set E) ⊆ (B : Set E)) :
    (∃ H : E × E → ℝ,ContDiffOn ℝ ∞ H ((V : Set E) ×ˢ (V : Set E)) ∧
      EqOn (fun p : E × E => G p-GB p) H (OffDiagonal (V : Set E)) ∧
      T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) -
      TB.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeProductDomain V V)
        (fun p : E × E => chartVolume g p.1*H p*chartVolume g p.2)
        (volume.restrict (nativeProductDomain V V : Set (E × E))) ⊤) ∧
    (∃ rho > 0,closedBall (0 : E) rho ⊆ (S : Set E) ∧
      ((m+1=2) → ∃ C0 : ℝ,0 ≤ C0 ∧
        ∀ x ∈ closedBall (0 : E) rho,∀ y ∈ closedBall (0 : E) rho,x ≠ y →
          |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)| ≤ C0) ∧
      ((3 ≤ m+1) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q) ∧
      ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧
        (((m+1)=2) → ∀ x ∈ closedBall (0 : E) rho,
          ∀ y ∈ closedBall (0 : E) rho,x ≠ y →
            ∀ k : ℕ,0 < k → k ≤ j → ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^k) ∧
        ((3 ≤ m+1) → ∀ x ∈ closedBall (0 : E) rho,
          ∀ y ∈ closedBall (0 : E) rho,x ≠ y →
            ∀ k ≤ j,‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^(((m+1)-2)+k))) ∧
    (∀ (lam : ℝ) (hlam : 0 < lam),
        let Sd := nativeDilatedDomain S lam
        let gd := dilatedMetric g lam
        let Td := nativeDilatedProductDistribution S T lam hlam.ne'
        let Gd := dilatedGreen G lam
        let hgd : SmoothMetric (Sd : Set E) gd := smoothMetric_dilated hg lam
        ContDiffOn ℝ ∞ Gd (OffDiagonal (Sd : Set E)) ∧
        (∀ psi : 𝓓(nativeProductDomain Sd Sd,ℝ),
          Td psi = Td (nativeProductTestSwap Sd Sd psi)) ∧
        (∀ psi : 𝓓(nativeProductDomain Sd Sd,ℝ),
          Td (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) Sd Sd gd hgd psi) =
            ∫ x,psi (x,x)*chartVolume gd x ∂volume.restrict (Sd : Set E)) ∧
        (∀ psi : 𝓓(nativeProductDomain Sd Sd,ℝ),
          Td (nativeSecondVariableMetricNegativeTest (Nat.succ_pos m) Sd gd hgd psi) =
            ∫ x,psi (x,x)*chartVolume gd x ∂volume.restrict (Sd : Set E)) ∧
        Td.comp (TestFunction.monoCLM ℝ :
          𝓓(nativeOffDiagonalDomain Sd,ℝ) →L[ℝ] 𝓓(nativeProductDomain Sd Sd,ℝ)) =
          Distribution.ofFun (nativeOffDiagonalDomain Sd)
            (fun p : E × E => chartVolume gd p.1*Gd p*chartVolume gd p.2)
            (volume.restrict (nativeOffDiagonalDomain Sd : Set (E × E))) ⊤) ∧
    (3 ≤ m+1 → ∀ (D : Set (E × E)),Bornology.IsBounded D →
      ∀ (delta : ℝ),0 < delta → (∀ p ∈ D,delta ≤ dist p.1 p.2) →
        ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ᶠ lam in nhds (0 : ℝ),0 < lam →
          ∀ p ∈ D,∀ k ≤ j,‖iteratedFDeriv ℝ k (dilatedGreen G lam) p‖ ≤ C) := by
  have hgB : SmoothMetric (B : Set E) g :=
    nativeSubdomain_smoothMetric S B (subset_closure.trans hBSclos) g hg
  refine ⟨?_,?_,?_,?_⟩
  · exact nativeMetricGreenDifference_local_distribution_comparison
      S B g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
      hn hBc hBSclos V hVc hVBclos
  · exact nativeMetricGreen_local_singularity_and_leading_all_orders
      hn S g hg T hT hSym G hG hToff h0
  · intro lam hlam
    exact native_metric_green_dilation hn S g hg T hT hSym G hG hToff lam hlam
  · intro h3 D hD delta hdelta hSep j
    exact nativeMetricGreen_uniform_dilation_on_bounded_separated_sets
      h3 S g hg T hT hSym G hG hToff h0 D hD delta hdelta hSep j

end WeightedCalderon.DistributionRegularity
