module
public import NativeMetricGreenDifferenceDistributionBridge
public import NativeMetricGreenDifferenceScalar
/-! Full native distribution comparison across the diagonal, from ONLY the two actual Green data and explicit cutoff geometry. The real LF tensor-density theorem and actual global source readings are used; no desired distribution identity or density certificate is assumed. Codex AI; attributed actual Green/cutoff/Mathlib proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreenDifference_distribution_comparison
    (S B : Opens Y) (hBS : B ≤ S) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set Y) g) (hgB : SmoothMetric (B : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)
    (TB : 𝓓'(nativeProductDomain B B,ℝ))
    (hTB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),
      TB (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) B B g hgB Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (B : Set Y))
    (hSymB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),TB Ψ = TB (nativeProductTestSwap B B Ψ))
    (GB : Y × Y → ℝ) (hGB : ContDiffOn ℝ ∞ GB (OffDiagonal (B : Set Y)))
    (hTBoff : TB.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain B,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain B)
        (fun z : Y × Y => chartVolume g z.1*GB z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain B : Set (Y × Y))) ⊤)
    (χ : 𝓓(B,ℝ)) (U : Set Y) (V : Opens Y) (hU : IsOpen U)
    (hUB : U ⊆ (B : Set Y)) (hVU : closure (V : Set Y) ⊆ U)
    (hχ : EqOn (χ : Y → ℝ) (fun _ => 1) U)
    (a : Y → Mat (m+1)) (ha : ContDiff ℝ ∞ a)
    (haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : Mat (m+1))) (B : Set Y))
:
    let K := tsupport (χ : Y → ℝ) \ U
    let L : Y × Y → ℝ := fun p => GB (p.2,p.1)
    let C := nativeMetricGreenDifferenceCorrection a χ G L K
    ContDiffOn ℝ ∞ C ((V : Set Y) ×ˢ (V : Set Y)) ∧
      EqOn (fun p : Y × Y => G p-GB p) C (OffDiagonal (V : Set Y)) ∧
      T.comp (TestFunction.monoCLM ℝ :
          𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) -
        TB.comp (TestFunction.monoCLM ℝ :
          𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
        Distribution.ofFun (nativeProductDomain V V)
          (fun z : Y × Y => chartVolume g z.1*C z*chartVolume g z.2)
          (volume.restrict (nativeProductDomain V V : Set (Y × Y))) ⊤ := by
  dsimp only
  let K := tsupport (χ : Y → ℝ) \ U
  let L : Y × Y → ℝ := fun p => GB (p.2,p.1)
  let C := nativeMetricGreenDifferenceCorrection a χ G L K
  have hVB : V ≤ B := subset_closure.trans (hVU.trans hUB)
  obtain ⟨hC,hEq⟩ := nativeMetricGreenDifference_scalar_comparison
    S B hBS g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
    χ U (V : Set Y) hU V.isOpen hUB hVU hχ a ha haG
  refine ⟨hC,hEq,?_⟩
  apply nativeMetricGreenDifference_distribution_of_source_difference
    (Nat.succ_pos m) S B V hBS hVB g hg hgB T hT TB hTB C hC
  intro f q hq
  let H : Compacts Y := ⟨tsupport (f : Y → ℝ),f.hasCompactSupport⟩
  let ff : 𝓓_{H}(Y,ℝ) :=
    ⟨f,f.contDiff,fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hHV : (H : Set Y) ⊆ (V : Set Y) := f.tsupport_subset
  obtain ⟨_,hAn⟩ := nativeMetricGreenDifference_source_annular_representation
    S B hBS g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
    χ U (V : Set Y) hU V.isOpen hUB hVU hχ a ha haG H hHV ff q hq
  change nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
    (enlargeNativeTest (hVB.trans hBS) f) q -
      nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB
        (enlargeNativeTest hVB f) q =
      ∫ y in (H : Set Y),(chartVolume g y*f y)*C (q,y) at hAn
  have hset : (∫ y in (H : Set Y),(chartVolume g y*f y)*C (q,y)) =
      ∫ y,(chartVolume g y*f y)*C (q,y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hz : f y=0 := image_eq_zero_of_notMem_tsupport hy
      rw [hz,mul_zero,zero_mul])
  exact hAn.trans hset

end WeightedCalderon.DistributionRegularity
