module
public import FullPaperH01SourceBridge
public import FullPaperWeightedEnergyIntegrability
public import production_contract_full.WeightedSourceVocabulary
public import SingularH10Source
/-! Exact genuine critical finite-energy H01 class in the pure and native
formulations. No critical or integrability restriction is omitted, and no
smooth-only approximation replaces the full rough test class.
Codex AI; actual graph and tensor bounds are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem h01Gradient_eq_native_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} (U : H01 Ω) :
    h01Gradient U =ᵐ[domainMeasure Ω]
      (wkpGradientCLM (toNativeH01 U).val : Space n → Space n) := by
  simpa only [h01Gradient,toNativeH01,domainMeasure] using!
    (h1Gradient_eq_native_ae U.val)

theorem weightedH01_correction_iff_native {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (ham : AEStronglyMeasurable a (domainMeasure Ω))
    (hγnonneg : ∀ᵐ x ∂domainMeasure Ω,0 ≤ γ x) (U : H01 Ω) :
    IsWeightedCorrection Ω p γ a (h01Base U) (h01Gradient U) ↔
      (∀ᵐ x ∂domainMeasure Ω,a x=0 → wkpGradientCLM (toNativeH01 U).val x=0) ∧
      Integrable (fun x => ⟪wkpGradientCLM (toNativeH01 U).val x,
        WeightedCalderon.fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (toNativeH01 U).val x)⟫_ℝ) (domainMeasure Ω) := by
  have hG := h01Gradient_eq_native_ae U
  have hCrit :
      (∀ᵐ x ∂domainMeasure Ω,a x=0 → h01Gradient U x=0) ↔
      (∀ᵐ x ∂domainMeasure Ω,a x=0 → wkpGradientCLM (toNativeH01 U).val x=0) := by
    constructor
    · intro h
      filter_upwards [hG,h] with x hx hcx hax
      exact hx.symm.trans (hcx hax)
    · intro h
      filter_upwards [hG,h] with x hx hcx hax
      exact hx.trans (hcx hax)
  have hQ :
      Integrable (fun x => ⟪h01Gradient U x,
        fluxDerivative p (γ x) (a x) (h01Gradient U x)⟫_ℝ) (domainMeasure Ω) ↔
      Integrable (fun x => ⟪wkpGradientCLM (toNativeH01 U).val x,
        WeightedCalderon.fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (toNativeH01 U).val x)⟫_ℝ) (domainMeasure Ω) := by
    constructor
    · intro hi
      apply hi.congr
      filter_upwards [hG] with x hx
      rw [hx,fluxDerivative_eq_source]
    · intro hi
      apply hi.congr
      filter_upwards [hG] with x hx
      rw [hx,fluxDerivative_eq_source]
  have hMem := h1_memW1p Ω U.val
  simp only [IsWeightedCorrection,if_pos hp2]
  constructor
  · rintro ⟨_hm,_hz,hc,he⟩
    refine ⟨hCrit.mp hc,hQ.mp ?_⟩
    exact (weighted_energy_integrable_iff_tensor (domainMeasure Ω) p hp γ a
      (h01Gradient U) hγm ham hMem.gradient_memLp.aestronglyMeasurable hγnonneg hc).mp he
  · rintro ⟨hc,he⟩
    have hc0 := hCrit.mpr hc
    refine ⟨hMem,U.property,hc0,?_⟩
    exact (weighted_energy_integrable_iff_tensor (domainMeasure Ω) p hp γ a
      (h01Gradient U) hγm ham hMem.gradient_memLp.aestronglyMeasurable hγnonneg hc0).mpr
        (hQ.mpr he)

end PalomarPaper
end
