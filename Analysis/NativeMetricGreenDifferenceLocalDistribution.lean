module
public import NativeMetricGreenDifferenceDistribution
public import Proof.CalderonN.CompactSmoothExtension
/-! Local smooth FULL NATIVE DISTRIBUTION comparison from only the two original native Green
data and relatively compact open neighborhoods. The coefficient extension,
compact cutoff, plateau neighborhood and annular formula are constructed
internally. Genuine tensor density proves equality on ALL product tests across the diagonal.
Codex AI, with attributed native and cutoff calculus. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN CalderonN.Elliptic
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))
theorem nativeMetricGreenDifference_local_distribution_comparison
    (S B : Opens Y) (g : MetricField (m+1))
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
    (hn : 2 ≤ m+1)
    (hBc : IsCompact (closure (B : Set Y))) (hBSclos : closure (B : Set Y) ⊆ (S : Set Y))
    (V : Opens Y) (hVc : IsCompact (closure (V : Set Y)))
    (hVBclos : closure (V : Set Y) ⊆ (B : Set Y)) :
    ∃ C : Y × Y → ℝ,ContDiffOn ℝ ∞ C ((V : Set Y) ×ˢ (V : Set Y)) ∧
      EqOn (fun p : Y × Y => G p-GB p) C (OffDiagonal (V : Set Y)) ∧
      T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) -
      TB.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeProductDomain V V)
        (fun z : Y × Y => chartVolume g z.1*C z*chartVolume g z.2)
        (volume.restrict (nativeProductDomain V V : Set (Y × Y))) ⊤ := by
  let hBS : B ≤ S := subset_closure.trans hBSclos
  let a0 : Y → Mat (m+1) := fun z i j => divergenceCoeff g z i j
  have ha0 : ContDiffOn ℝ ∞ a0 (S : Set Y) :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => contDiffOn_divergenceCoeff hg i j))
  obtain ⟨a,ha,_,W,hW,hBW,hWS,haEq⟩ :=
    exists_contDiff_extension_near_compact S.isOpen hBc hBSclos ha0
  have haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : Mat (m+1))) (B : Set Y) :=
    fun z hz => haEq (hBW (subset_closure hz))
  obtain ⟨χ,hχ,hχK,hχB,hOne⟩ := exists_plateau_cutoff B.isOpen hVc hVBclos
  let χB : 𝓓(B,ℝ) := ⟨χ,hχ,hχK,hχB⟩
  let U := interior {z : Y | χ z = 1} ∩ (B : Set Y)
  have hU : IsOpen U := isOpen_interior.inter B.isOpen
  have hVU : closure (V : Set Y) ⊆ U := by
    intro z hz
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,hVBclos hz⟩
    exact hOne z hz
  have hχU : EqOn (χB : Y → ℝ) (fun _ => 1) U := by
    intro z hz
    have hz' : z ∈ {w : Y | χ w = 1} :=
      (interior_subset : interior {w : Y | χ w = 1} ⊆ {w : Y | χ w = 1}) hz.1
    exact hz'
  have hC := nativeMetricGreenDifference_distribution_comparison
    S B hBS g hg hgB T hT hSym G hG hToff TB hTB hSymB GB hGB hTBoff
    χB U V hU inter_subset_right hVU hχU a ha haG
  exact ⟨nativeMetricGreenDifferenceCorrection a χB G (fun p : Y × Y => GB (p.2,p.1))
    (tsupport (χB : Y → ℝ) \ U),hC⟩

end WeightedCalderon.DistributionRegularity
end
