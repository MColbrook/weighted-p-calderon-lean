module
public import NativeMetricPointFamilyRestriction
public import NativeMetricTestRestriction
import Mathlib.Tactic

/-! Restrictions of the SAME actual canonical metric point distribution.
The all-test point law and punctured density-weighted column reading commute
with genuine test inclusion. No column-law or inverse certificate is supplied.
New AI assembly Codex AI; attributed native source tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenPointDistribution_restricted_negative_test
    (hn : 0<n) (S Ω : Opens E) (hΩS : Ω≤S)
    (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (hgΩ : SmoothMetric (Ω : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (q : E) (hq : q∈(Ω : Set E)) (phi : 𝓓(Ω,ℝ)) :
    ((nativeMetricGreenPointDistribution hn S g hg T hT q (hΩS hq)).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ)))
        (nativeMetricNegativeTestCLM hn Ω g hgΩ phi)=phi q := by
  change nativeMetricGreenPointDistribution hn S g hg T hT q (hΩS hq)
    (TestFunction.monoCLM ℝ (nativeMetricNegativeTestCLM hn Ω g hgΩ phi))=phi q
  rw [← enlargeNativeTest_eq_monoCLM hΩS,
    ← nativeMetricNegativeTestCLM_enlarge hn Ω S hΩS g hgΩ hg phi]
  exact nativeMetricGreenPointDistribution_negative_test
    hn S g hg T hT hSym q (hΩS hq) (enlargeNativeTest hΩS phi)

theorem nativeMetricGreenPointDistribution_restricted_punctured_reading
    (hn : 0<n) (S Ω : Opens E) (hΩS : Ω≤S)
    (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E×E => chartVolume g p.1*G p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤)
    (q : E) (hq : q∈(Ω : Set E)) :
    let U := (nativeMetricGreenPointDistribution hn S g hg T hT q (hΩS hq)).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))
    let O : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
    U.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
      Distribution.ofFun O (fun x => G (x,q)*chartVolume g x)
        (volume.restrict (O : Set E)) ⊤ := by
  dsimp only
  let O : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
  let V : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
  have hOΩ : O≤Ω := sdiff_subset
  have hOV : O≤V := fun x hx => ⟨hΩS hx.1,hx.2⟩
  let Uq := nativeMetricGreenPointDistribution hn S g hg T hT q (hΩS hq)
  have hRead := nativeMetricGreenPointDistribution_punctured_reading
    hn S g hg T hT hSym G hG hToff q (hΩS hq)
  rw [native_distribution_restrict_trans S Ω O hOΩ hΩS Uq]
  rw [← native_distribution_restrict_trans S V O hOV sdiff_subset Uq,hRead]
  have hH : ContDiffOn ℝ ∞ (fun x => G (x,q)*chartVolume g x) (V : Set E) :=
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1,hΩS hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)).mul
      ((contDiffOn_metric_volume hg).mono sdiff_subset)
  exact native_ofFun_restrict O V hOV _
    (hH.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)

end WeightedCalderon.DistributionRegularity
