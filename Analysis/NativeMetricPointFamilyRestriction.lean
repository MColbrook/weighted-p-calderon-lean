module
public import NativeMetricGreenPointEuclidean
import Mathlib.Tactic

/-! Actual restrictions of the SAME canonical native Green point functional to
a smaller domain with genuine coefficient germs. The literal punctured reading
and matrix point law are derived from original product-distribution Green data.
No new column-integrability, inverse or source-law certificate is introduced.
New assembly: Codex AI; previously attributed canonical native
source evaluation, density normalization and restriction proofs are reused. -/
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

theorem exists_native_metric_point_family_on_subdomain
    (hn : 0 < n) (S Ω : Opens E) (hΩS : Ω ≤ S)
    (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (b : Fin n → Fin n → E → ℝ) (hb : ∀ i j,ContDiff ℝ ∞ (b i j))
    (hGerm : ∀ x ∈ (Ω : Set E),∀ i j,
      b i j =ᶠ[nhds x] fun y => divergenceCoeff g y i j) :
    ∃ U : E → 𝓓'(Ω,ℝ),
      (∀ q (hq : q ∈ (Ω : Set E)),U q =
        (nativeMetricGreenPointEuclidean hn S g hg T hT q (hΩS hq)).comp
          (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))) ∧
      (∀ q ∈ (Ω : Set E),∀ psi : 𝓓(Ω,ℝ),
        U q (matrixTestOperator b hb Ω psi) = psi q) ∧
      (∀ q ∈ (Ω : Set E),
        (U q).comp (TestFunction.monoCLM ℝ :
          𝓓(⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
          (fun x => G (x,q)) (volume.restrict ((Ω : Set E) \ {q})) ⊤) := by
  classical
  let U : E → 𝓓'(Ω,ℝ) := fun q => if hq : q ∈ (Ω : Set E) then
    (nativeMetricGreenPointEuclidean hn S g hg T hT q (hΩS hq)).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ)) else 0
  have hU (q : E) (hq : q ∈ (Ω : Set E)) : U q =
      (nativeMetricGreenPointEuclidean hn S g hg T hT q (hΩS hq)).comp
        (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ)) := by
    dsimp only [U]
    rw [dif_pos hq]
  refine ⟨U,hU,?_,?_⟩
  · intro q hq psi
    rw [hU q hq]
    exact nativeMetricGreenPointEuclidean_restricted_matrix_action
      hn S Ω hΩS g hg T hT hSym q (hΩS hq) b hb hGerm psi
  · intro q hq
    let R : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
    let V : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
    have hRΩ : R ≤ Ω := sdiff_subset
    have hRV : R ≤ V := fun x hx => ⟨hΩS hx.1,hx.2⟩
    let Uq := nativeMetricGreenPointEuclidean hn S g hg T hT q (hΩS hq)
    have hRead := nativeMetricGreenPointEuclidean_punctured_reading
      hn S g hg T hT hSym G hG hToff q (hΩS hq)
    rw [hU q hq]
    rw [native_distribution_restrict_trans S Ω R hRΩ hΩS Uq]
    rw [← native_distribution_restrict_trans S V R hRV sdiff_subset Uq,hRead]
    have hGq : ContDiffOn ℝ ∞ (fun x => G (x,q)) (V : Set E) :=
      hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x hx => ⟨hx.1,hΩS hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
    exact native_ofFun_restrict R V hRV _
      (hGq.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)

end WeightedCalderon.DistributionRegularity
