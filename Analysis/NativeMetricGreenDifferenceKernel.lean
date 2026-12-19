module
public import NativeMetricGreenDifferenceTestIntegrals
/-! Genuine off-source kernel integration for the difference of the SAME
canonical native source potentials on two domains. All integrability comes
from compact off-pole smoothness. Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_compact_Green_integrable_off_support
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (f : 𝓓(S,ℝ)) (q : E) (hq : q ∈ (S : Set E))
    (hqf : q ∉ tsupport (f : E → ℝ)) :
    Integrable (fun z => G (q,z)*f z*chartVolume g z) := by
  let O : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
  let fO : 𝓓(O,ℝ) := ⟨f,f.contDiff,f.hasCompactSupport,by
    intro z hz
    exact ⟨f.tsupport_subset hz,fun he => hqf ((mem_singleton_iff.mp he) ▸ hz)⟩⟩
  have ha : ContDiffOn ℝ ∞ (fun z => G (q,z)*chartVolume g z) (O : Set E) :=
    (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz =>
      ⟨hq,hz.1,fun he => hz.2 (mem_singleton_iff.mpr he.symm)⟩)).mul
      ((contDiffOn_metric_volume hg).mono sdiff_subset)
  have hI := nativeMetricGreenDifference_compact_mul_integrable O _ ha fO
  apply hI.congr
  filter_upwards with z
  change (G (q,z)*chartVolume g z)*f z = G (q,z)*f z*chartVolume g z
  ring

variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreenDifference_source_kernel_difference_off_support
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
    (f : 𝓓(B,ℝ)) (q : Y) (hq : q ∈ (B : Set Y))
    (hqf : q ∉ tsupport (f : Y → ℝ)) :
    Integrable (fun y => (G (q,y)-GB (q,y))*f y*chartVolume g y) ∧
      nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (enlargeNativeTest hBS f) q -
        nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB f q =
          ∫ y,(G (q,y)-GB (q,y))*f y*chartVolume g y := by
  let fS := enlargeNativeTest hBS f
  have hqS : q ∈ (S : Set Y) := hBS hq
  have hqfS : q ∉ tsupport (fS : Y → ℝ) := hqf
  have hIG : Integrable (fun y => G (q,y)*f y*chartVolume g y) :=
    nativeMetricGreenDifference_compact_Green_integrable_off_support S g hg G hG fS q hqS hqfS
  have hIB : Integrable (fun y => GB (q,y)*f y*chartVolume g y) :=
    nativeMetricGreenDifference_compact_Green_integrable_off_support B g hgB GB hGB f q hq hqf
  have hreadS := native_metric_kernel_source_integral_off_support S g hg T G hG hToff fS
    (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT fS)
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT fS)
    (nativeMetricGreenSourcePotential_reading (Nat.succ_pos m) S g hg T hT fS)
  have hreadB := native_metric_kernel_source_integral_off_support B g hgB TB GB hGB hTBoff f
    (nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB f)
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) B g hgB TB hTB f)
    (nativeMetricGreenSourcePotential_reading (Nat.succ_pos m) B g hgB TB hTB f)
  refine ⟨(hIG.sub hIB).congr (Filter.Eventually.of_forall (fun y => by
    change G (q,y)*f y*chartVolume g y-GB (q,y)*f y*chartVolume g y =
      (G (q,y)-GB (q,y))*f y*chartVolume g y
    ring)),?_⟩
  change nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT fS q -
    nativeMetricGreenSourcePotential (Nat.succ_pos m) B g hgB TB hTB f q = _
  rw [hreadS ⟨hqS,hqfS⟩,hreadB ⟨hq,hqf⟩]
  change (∫ y,G (q,y)*f y*chartVolume g y)-(∫ y,GB (q,y)*f y*chartVolume g y) = _
  rw [← integral_sub hIG hIB]
  apply integral_congr_ae
  filter_upwards with y
  ring

end WeightedCalderon.DistributionRegularity
end
