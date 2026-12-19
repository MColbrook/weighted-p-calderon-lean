module
public import NativeL2FluxDifferentiation
public import NativeLipschitzFluxUnweighting
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
/-! Two genuine L2 scalar sources with the same LOCAL H10 pairings agree
almost everywhere on the actual open room. Actual smooth compact tests
have the required support, and Mathlib's distributional fundamental lemma
identifies the same source. No derivative, continuity, boundary nullity or
extra density certificate is supplied. Codex AI; pinned native
test identities and Mathlib fundamental lemma reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem actual_native_L2_sources_eq_on_open_of_local_H10_pairings {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (f g : DerivLp n 2 Ω)
    (hPair : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x = 0) →
      ⟪f,baseCoordCLM V⟫_ℝ = ⟪g,baseCoordCLM V⟫_ℝ) :
    (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (Ω ∩ S)] g := by
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ S
  have hV : IsOpen V := hΩ.inter hS
  have hVΩ : V ⊆ Ω := inter_subset_left
  have hMem : MemLp (fun x => f x-g x) 2 (domainMeasure n V) :=
    ((Lp.memLp f).sub (Lp.memLp g)).mono_measure (domainMeasure_le hVΩ)
  have hLoc : LocallyIntegrableOn (fun x => f x-g x) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hMem.locallyIntegrable (by norm_num))
  have hZero : ∀ᵐ x ∂volume,x ∈ V → f x-g x = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro φ hφ hφc hφV
    let ψ : TestFunctionOn n Ω :=
      ⟨⟨φ,hφ,hφc,subset_univ _⟩,hφV.trans hVΩ⟩
    have hBase : (baseCoordCLM (testFunctionToH10 ψ) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] φ := baseCoordCLM_testFunction_apply_ae ψ
    have hSupport : ∀ᵐ x ∂domainMeasure n Ω,x ∉ S →
        baseCoordCLM (testFunctionToH10 ψ) x = 0 := by
      filter_upwards [hBase] with x hx
      intro hnot
      rw [hx]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hnot (hφV ht).2)
    have hPairing := hPair (testFunctionToH10 ψ) hSupport
    rw [inner_base_testFunction_eq_integral,inner_base_testFunction_eq_integral] at hPairing
    change (∫ x,f x*φ x ∂domainMeasure n Ω) = ∫ x,g x*φ x ∂domainMeasure n Ω at hPairing
    have hφMem : MemLp φ 2 (domainMeasure n Ω) := (Lp.memLp (baseCoordCLM (testFunctionToH10 ψ))).ae_eq hBase
    have hif := (Lp.memLp f).integrable_mul hφMem
    have hig := (Lp.memLp g).integrable_mul hφMem
    have hNull : (∫ x,φ x*(f x-g x) ∂domainMeasure n Ω) = 0 := by
      calc
        _ = ∫ x,(f x*φ x-g x*φ x) ∂domainMeasure n Ω :=
          integral_congr_ae (Eventually.of_forall fun x => by ring)
        _ = (∫ x,f x*φ x ∂domainMeasure n Ω)-(∫ x,g x*φ x ∂domainMeasure n Ω) :=
          integral_sub hif hig
        _ = 0 := sub_eq_zero.mpr hPairing
    have hRestrict : (∫ x,φ x*(f x-g x) ∂domainMeasure n Ω) =
        ∫ x,φ x*(f x-g x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport φ := fun ht => hx (hVΩ (hφV ht))
      rw [image_eq_zero_of_notMem_tsupport hnot,zero_mul]
    simpa only [smul_eq_mul] using hRestrict.symm.trans hNull
  have hRestricted : ∀ᵐ x ∂domainMeasure n V,f x-g x = 0 :=
    (ae_restrict_iff' hV.measurableSet).mpr hZero
  exact hRestricted.mono fun _ hx => sub_eq_zero.mp hx

end WeightedCalderon.CriticalRegularity
