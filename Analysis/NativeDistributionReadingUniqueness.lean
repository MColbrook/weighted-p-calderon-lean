module

public import NativeDistributionRestriction
public import LocalEllipticDistributionSmooth
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! True local native function-distribution readings agree pointwise on overlaps.
Actual ofFun injectivity gives AE equality for the correctly restricted volume;
full support and genuine continuity give pointwise equality. Metric-density
readings cancel the actual nonzero density. No uniqueness/compatibility field.
Codex AI; Mathlib ofFun injectivity/full support and
root's actual native restriction construction are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_smooth_function_distribution_injective
    (O : Opens E) (f g : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f (O : Set E))
    (hg : ContDiffOn ℝ ∞ g (O : Set E))
    (he : Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ =
      Distribution.ofFun O g (volume.restrict (O : Set E)) ⊤) :
    EqOn f g (O : Set E) := by
  have hfi : LocallyIntegrableOn f (O : Set E) (volume.restrict (O : Set E)) :=
    hf.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hgi : LocallyIntegrableOn g (O : Set E) (volume.restrict (O : Set E)) :=
    hg.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hae := Distribution.ofFun_injective hfi hgi he
  have hae' : f =ᵐ[volume.restrict (O : Set E)] g := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet, inter_self] using hae
  exact Measure.eqOn_open_of_ae_eq hae' O.isOpen hf.continuousOn hg.continuousOn

theorem native_distribution_density_readings_agree
    (S O V : Opens E) (hOS : O ≤ S) (hVS : V ≤ S)
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0)
    (T : 𝓓'(S,ℝ)) (f g : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f (O : Set E))
    (hg : ContDiffOn ℝ ∞ g (V : Set E))
    (hTf : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O (fun x => ρ x*f x) (volume.restrict (O : Set E)) ⊤)
    (hTg : T.comp (TestFunction.monoCLM ℝ : 𝓓(V,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun V (fun x => ρ x*g x) (volume.restrict (V : Set E)) ⊤) :
    EqOn f g ((O : Set E) ∩ (V : Set E)) := by
  let W : Opens E := O ⊓ V
  have hWO : W ≤ O := inf_le_left
  have hWV : W ≤ V := inf_le_right
  have hff : ContDiffOn ℝ ∞ (fun x => ρ x*f x) (O : Set E) :=
    (hρ.mono hOS).mul hf
  have hgg : ContDiffOn ℝ ∞ (fun x => ρ x*g x) (V : Set E) :=
    (hρ.mono hVS).mul hg
  have hfi : LocallyIntegrableOn (fun x => ρ x*f x) (O : Set E)
      (volume.restrict (O : Set E)) :=
    hff.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hgi : LocallyIntegrableOn (fun x => ρ x*g x) (V : Set E)
      (volume.restrict (V : Set E)) :=
    hgg.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
  have hef : T.comp (TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun W (fun x => ρ x*f x) (volume.restrict (W : Set E)) ⊤ := by
    rw [← native_distribution_restrict_trans S O W hWO hOS T, hTf]
    exact native_ofFun_restrict W O hWO _ hfi
  have heg : T.comp (TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun W (fun x => ρ x*g x) (volume.restrict (W : Set E)) ⊤ := by
    rw [← native_distribution_restrict_trans S V W hWV hVS T, hTg]
    exact native_ofFun_restrict W V hWV _ hgi
  have he := native_smooth_function_distribution_injective W
    (fun x => ρ x*f x) (fun x => ρ x*g x)
    (hff.mono hWO) (hgg.mono hWV) (hef.symm.trans heg)
  intro x hx
  exact mul_left_cancel₀ (hρne x (hOS hx.1)) (he hx)

end WeightedCalderon.DistributionRegularity
end
