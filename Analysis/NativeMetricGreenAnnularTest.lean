
module
public import NativeMetricGreenColumnReading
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


theorem native_metric_green_annular_negative_test_pairing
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

    (φ : 𝓓(S,ℝ))
    (hsep : q ∉ tsupport
      (nativeMetricNegativeTestCLM hn S g hg φ : E → ℝ)) :
    Integrable (fun x => G (x,q)*(-laplace g φ x)*chartVolume g x) ∧
      (∫ x in (S : Set E),G (x,q)*(-laplace g φ x)*chartVolume g x) = φ q := by
  let F : 𝓓(S,ℝ) := nativeMetricNegativeTestCLM hn S g hg φ
  have hFq : q ∉ tsupport (F : E → ℝ) := hsep
  let O : Set E := (S : Set E) \ {q}
  have hO : IsOpen O := S.isOpen.sdiff isClosed_singleton
  have hFS : tsupport (F : E → ℝ) ⊆ O := by
    intro x hx
    refine ⟨F.tsupport_subset hx,?_⟩
    exact fun he => hFq ((mem_singleton_iff.mp he) ▸ hx)
  have hH : ContDiffOn ℝ ∞ (fun x => G (x,q)*chartVolume g x) O :=
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1,hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)).mul
      ((contDiffOn_metric_volume hg).mono sdiff_subset)
  have hglob : ContDiff ℝ ∞ (fun x => F x*(G (x,q)*chartVolume g x)) :=
    CalderonN.Elliptic.contDiff_mul_of_tsupport_subset hO F.contDiff hFS hH
  have hcompact : HasCompactSupport (fun x => F x*(G (x,q)*chartVolume g x)) :=
    F.hasCompactSupport.mono (fun x hx hz => hx (by
      change F x*(G (x,q)*chartVolume g x) = 0
      rw [hz,zero_mul]))
  have hI : Integrable (fun x => G (x,q)*(-laplace g φ x)*chartVolume g x) := by
    apply (hglob.continuous.integrable_of_hasCompactSupport hcompact).congr
    filter_upwards with x
    change (nativeMetricNegativeTestCLM hn S g hg φ x)*(G (x,q)*chartVolume g x) = _
    rw [nativeMetricNegativeTestCLM_apply]
    ring
  have heq : (∫ x,G (x,q)*(-laplace g φ x)*chartVolume g x) =
      ∫ x,G (q,x)*F x*chartVolume g x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [← nativeMetricNegativeTestCLM_apply hn S g hg φ x]
    change G (x,q)*F x*chartVolume g x = G (q,x)*F x*chartVolume g x
    by_cases hz : F x = 0
    · simp only [hz,mul_zero,zero_mul]
    · have hxs : x ∈ tsupport (F : E → ℝ) :=
        subset_tsupport F (Function.mem_support.mpr hz)
      have hxS := F.tsupport_subset hxs
      have hxq : x ≠ q := fun hh => hFq (hh ▸ hxs)
      rw [native_metric_green_offDiagonal_symmetry S g hg T hSym G hG hToff
        x hxS q hq hxq]
  have hrep := native_metric_kernel_source_integral_off_support S g hg T G hG hToff
    F (nativeMetricGreenSourcePotential hn S g hg T hT F)
    (nativeMetricGreenSourcePotential_smooth hn S g hg T hT F)
    (nativeMetricGreenSourcePotential_reading hn S g hg T hT F)
  have hvalue : (∫ x,G (x,q)*(-laplace g φ x)*chartVolume g x) = φ q :=
    heq.trans ((hrep ⟨hq,hFq⟩).symm.trans
      (nativeMetricGreenSourcePotential_compact_inverse hn S g hg T hT hSym φ hq))
  have hzero (x : E) (hx : x ∉ (S : Set E)) :
      G (x,q)*(-laplace g φ x)*chartVolume g x = 0 := by
    have hz : F x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (F.tsupport_subset h))
    have hnF : -laplace g φ x = 0 :=
      (nativeMetricNegativeTestCLM_apply hn S g hg φ x).symm.trans hz
    rw [hnF,mul_zero,zero_mul]
  exact ⟨hI,(setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hvalue⟩

end WeightedCalderon.DistributionRegularity
end
