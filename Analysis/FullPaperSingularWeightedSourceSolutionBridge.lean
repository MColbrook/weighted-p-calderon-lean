module
public import FullPaperSingularH01AdmissibleBridge
/-! Exact full constrained H01 source-law conversion. Both formulations use
Lebesgue volume on the SAME domain, every actual rough admissible H01 test,
its critical-set gradient constraint and finite ORIGINAL weighted energy.
No PDE/covariance/regularity certificate is introduced. Codex AI;
attributed native singular forms and full Sobolev/energy bridges are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem h01_tensor_pairing_eq_native_ae {n : ℕ}
    {Omega : TopologicalSpace.Opens (Space n)} (p : ℝ)
    (gamma : Space n → ℝ) (a : Space n → Space n) (U V : H01 Omega) :
    (fun x => ⟪h01Gradient U x,
      fluxDerivative p (gamma x) (a x) (h01Gradient V x)⟫_ℝ)
      =ᵐ[domainMeasure Omega]
    (fun x => ⟪wkpGradientCLM (toNativeH01 U).val x,
      WeightedCalderon.fluxDerivative p (gamma x) (a x)
        (wkpGradientCLM (toNativeH01 V).val x)⟫_ℝ) := by
  filter_upwards [h01Gradient_eq_native_ae U,h01Gradient_eq_native_ae V]
    with x hU hV
  rw [hU,hV,fluxDerivative_eq_source]

theorem h01_source_load_integrable {n : ℕ}
    {Omega : TopologicalSpace.Opens (Space n)}
    (F : Lp ℝ 2 (domainMeasure Omega)) (V : H01 Omega) :
    Integrable (fun x => F x*h01Base V x) (domainMeasure Omega) := by
  exact (Lp.memLp F).integrable_mul
    (Lp.memLp (hkCoordinate V.val (jetBaseIndex n 1)))

theorem singularWeightedSourceSolution_iff_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : AEStronglyMeasurable gamma (domainMeasure D.carrier))
    (ha : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ gamma x)
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (U : H01 D.carrier) :
    IsSingularWeightedSourceSolution D.carrier p gamma a F U ↔
      SingularSource.IsH10SourceSolution (toSourceDomain D) p gamma a F
        (toNativeH01 U) := by
  constructor
  · rintro ⟨hU,hform⟩
    obtain ⟨hcrit,henergy⟩ :=
      (weightedH01_correction_iff_native D.carrier p hp hp2 gamma a
        hgamma ha hnonneg U).mp hU
    refine ⟨hcrit,henergy,?_⟩
    intro W hcritW henergyW
    let V : H01 D.carrier := ofNativeH01 W
    have hround : toNativeH01 V=W := toNative_ofNative_H01 W
    have hV : IsWeightedCorrection D.carrier p gamma a (h01Base V) (h01Gradient V) :=
      (weightedH01_correction_iff_native D.carrier p hp hp2 gamma a
        hgamma ha hnonneg V).mpr (by
          rw [hround]
          exact ⟨hcritW,henergyW⟩)
    obtain ⟨hi,_hload,heq⟩ := hform V hV
    have hcross := h01_tensor_pairing_eq_native_ae p gamma a U V
    rw [hround] at hcross
    refine ⟨hi.congr hcross,?_⟩
    have hread : (fun x => F x*h01Base V x) =
        (fun x => F x*(wkpCoordinateCLM (baseIndex (m+1) 1) W.val) x) := by
      change (fun x => F x*(wkpCoordinateCLM (baseIndex (m+1) 1)
        (toNativeH01 V).val) x) = _
      rw [hround]
      rfl
    rw [hread] at heq
    exact (integral_congr_ae hcross).symm.trans heq
  · intro hU
    refine ⟨(weightedH01_correction_iff_native D.carrier p hp hp2 gamma a
      hgamma ha hnonneg U).mpr ⟨hU.1,hU.2.1⟩,?_⟩
    intro V hV
    obtain ⟨hcritV,henergyV⟩ :=
      (weightedH01_correction_iff_native D.carrier p hp hp2 gamma a
        hgamma ha hnonneg V).mp hV
    have hs := hU.2.2 (toNativeH01 V) hcritV henergyV
    have hcross := h01_tensor_pairing_eq_native_ae p gamma a U V
    refine ⟨hs.1.congr hcross.symm,h01_source_load_integrable F V,?_⟩
    exact (integral_congr_ae hcross).trans hs.2

end PalomarPaper
end
