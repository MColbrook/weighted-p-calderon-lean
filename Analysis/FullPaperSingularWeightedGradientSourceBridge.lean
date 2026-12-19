module
public import FullPaperH01SourceBridge
public import FullPaperWeightedEnergyIntegrability
public import SingularFormRange
public import SingularH10Minimum
/-! Exact pure singular weighted-gradient range and completion. Actual finite
weighted norm is identified with the tensor energy, and every completion
element is realized by its genuine critical finite-energy H01 function.
Codex AI; the attributed singular form-range and actual
Sobolev graph correspondence are reused, without an assumed realization. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
  (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
  (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ N)
local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "M" => SingularCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  hp γ a hγm ham hγnonneg

include hp2 N hN haBound

theorem weightedGradientRange_eq_singular_source :
    weightedGradientRange D.carrier p γ a = {z | z∈(M).toSubmodule} := by
  ext z
  constructor
  · rintro ⟨w,h,hCorr,hz⟩
    have hClass : MemW1p D.carrier 2 w h ∧ HasZeroTrace D.carrier 2 w h ∧
        (∀ᵐ x ∂domainMeasure D.carrier,a x=0 → h x=0) ∧
        Integrable (fun x => γ x*‖a x‖^(p-2)*‖h x‖^2) (domainMeasure D.carrier) := by
      simpa only [IsWeightedCorrection,if_pos hp2] using hCorr
    have hQ := (weighted_energy_integrable_iff_tensor (domainMeasure D.carrier)
      p hp γ a h hγm ham hClass.1.gradient_memLp.aestronglyMeasurable
      hγnonneg hClass.2.2.1).mp hClass.2.2.2
    obtain ⟨W,_hWbase,hWgrad⟩ := WeakProblem.exists_H10_of_memW12_hasZeroTrace
      (toSourceDomain D) ((memW1p_iff_source D.carrier 2 w h).mp hClass.1) hClass.2.1
    have hWcrit : ∀ᵐ x ∂domainMeasure D.carrier,
        a x=0 → wkpGradientCLM W.val x=0 := by
      filter_upwards [hWgrad,hClass.2.2.1] with x hx hcx hax
      exact hx.trans (hcx hax)
    have hWQ : Integrable (fun x => ⟪wkpGradientCLM W.val x,
        WeightedCalderon.fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
        (domainMeasure D.carrier) := by
      apply hQ.congr
      filter_upwards [hWgrad] with x hx
      rw [hx]
      rfl
    obtain ⟨r,hr⟩ := SingularSource.exists_completion_of_finite_energy_H10
      (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound W hWcrit hWQ
    have heq : r.val=z := by
      apply Lp.ext
      have ht := SingularSource.h10Representative_tensor
        (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound r
      rw [hr] at ht
      filter_upwards [ht,hWgrad,hz] with x htx hwx hzx
      rw [hwx,tensorSqrt_apply] at htx
      exact htx.symm.trans hzx.symm
    rw [←heq]
    exact r.property
  · intro hz
    let r : (M).toSubmodule := ⟨z,hz⟩
    let W := SingularSource.h10Representative
      (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound r
    let U : H01 D.carrier := ofNativeH01 W
    have hG : h01Gradient U =ᵐ[domainMeasure D.carrier]
        (wkpGradientCLM W.val : Space (m+1) → Space (m+1)) := by
      change h1Gradient (ofNativeHk W.val) =ᵐ[domainMeasure D.carrier]
        (wkpGradientCLM W.val : Space (m+1) → Space (m+1))
      simpa only [toNative_ofNative_Hk,domainMeasure,toSourceDomain] using
        (h1Gradient_eq_native_ae (ofNativeHk W.val))
    have hMem := h1_memW1p D.carrier U.val
    have hCrit0 := SingularSource.h10Representative_critical
      (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound r
    have hCrit : ∀ᵐ x ∂domainMeasure D.carrier,a x=0 → h01Gradient U x=0 := by
      filter_upwards [hG,hCrit0] with x hx hcx hax
      exact hx.trans (hcx hax)
    have hQ0 := SingularSource.h10Representative_finite_energy
      (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound r
    have hQ : Integrable (fun x => ⟪h01Gradient U x,
        fluxDerivative p (γ x) (a x) (h01Gradient U x)⟫_ℝ)
        (domainMeasure D.carrier) := by
      apply hQ0.congr
      filter_upwards [hG] with x hx
      rw [hx]
      rfl
    have hEnergy := (weighted_energy_integrable_iff_tensor
      (domainMeasure D.carrier) p hp γ a (h01Gradient U)
      hγm ham hMem.gradient_memLp.aestronglyMeasurable hγnonneg hCrit).mpr hQ
    refine ⟨h01Base U,h01Gradient U,?_,?_⟩
    · simp only [IsWeightedCorrection,if_pos hp2]
      exact ⟨hMem,U.property,hCrit,hEnergy⟩
    · have ht := SingularSource.h10Representative_tensor
        (toSourceDomain D) hp hp2 c N hc hN γ a hγm ham hγlo haBound r
      filter_upwards [ht,hG] with x htx hgx
      change tensorSqrt p (γ x) (a x) (wkpGradientCLM W.val x)=z x at htx
      rw [←hgx,tensorSqrt_apply] at htx
      exact htx.symm

theorem weightedGradientSpace_eq_singular_source :
    weightedGradientSpace D.carrier p γ a = (M).toSubmodule := by
  have hSpan : Submodule.span ℝ {z | z∈(M).toSubmodule}=(M).toSubmodule := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ hx => hx)
    · intro x hx
      exact Submodule.subset_span hx
  unfold weightedGradientSpace
  rw [weightedGradientRange_eq_singular_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound]
  rw [hSpan]
  exact (M).isClosed'.submodule_topologicalClosure_eq

end PalomarPaper
end
