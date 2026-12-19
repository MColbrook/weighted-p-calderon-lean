module
public import NativeMetricGreenAllDimensionBounds
public import NativeMetricGreenDifferenceLocalDistribution
public import NativeMetricGreenDilation
import Mathlib.Tactic

/-! Accurate source-level comparison, sharp bounds and full native dilation
assembly toward Lemma5.2. Arbitrary relatively compact Bprime inside B is
retained. A given Dirichlet Green datum is a valid instance of the stronger
two-native-Green comparison. ONE quantitative radius precedes ALL orders.
The n>=3 leading coefficient asymptotic is NOT claimed by upper bounds here;
it remains separate until actually constructed. The planar leading logarithmic
remainder is proved internally. New AI assembly: Codex AI;
all separately reviewed root comparison/dilation/sharp proofs retain attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeSubdomain_smoothMetric
    (S B : Opens E) (hBS : B ≤ S) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set E) g) : SmoothMetric (B : Set E) g :=
  ⟨fun i j => (hg.1 i j).mono hBS,fun x hx => hg.2 x (hBS hx)⟩

theorem nativeMetricGreen_comparison_bounds_and_dilation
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
  · exact nativeMetricGreen_local_singularity_bounds_all_orders
      hn S g hg T hT hSym G hG hToff h0
  · intro lam hlam
    exact native_metric_green_dilation hn S g hg T hT hSym G hG hToff lam hlam
  · intro h3 D hD delta hdelta hSep j
    exact nativeMetricGreen_uniform_dilation_on_bounded_separated_sets
      h3 S g hg T hT hSym G hG hToff h0 D hD delta hdelta hSep j

end WeightedCalderon.DistributionRegularity
