module

public import CappedActualComponentSystem
public import PDE.Elliptic.Regularity.Coefficients.Restriction

/-!
# True normalized coefficients on a maximum-component gradient collar

The actual component/vector amplitude comparison puts a genuine gradient
collar into the real annulus of the literal clipped matrix. On that entire
smaller domain the true restricted coefficient equals its actual uniform
comparison class, hence inherits its genuine norm and ellipticity. This
argument works for every p and uses no global upper cap for the singular
full tensor. The remaining collar condition is an explicit intermediate
hypothesis, to be supplied by the actual source alternative.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem capped_relative_coefficients_eq_on_component_gradient_collar
    {n : ℕ} [Fact (0 < n)] {V S : Set (EuclideanSpace ℝ (Fin n))} (hSV : S ⊆ V)
    (W : WkpSpaceOn n 2 2 V)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (p ε L θ α0 k0 : ℝ) (hθ : 0 ≤ θ) (hk : θ ≤ k0)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hcap : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖)
    (hcollar : ∀ᵐ x ∂domainMeasure n S,
      k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖)
    (A D : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (hD : ∀ i j,(D i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*cappedRelativeLevelMatrixEntry p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) :
    ∀ i j,restrictDerivLp hSV (A i j)=restrictDerivLp hSV (D i j) := by
  have hr : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  have hscale : (θ/Real.sqrt (n : ℝ))*‖Q‖ ≤ θ*nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hr).mpr
    have hb := mul_le_mul_of_nonneg_left
      (native_vector_norm_le_sqrt_card_maximum_component (domainMeasure n V) Q) hθ
    nlinarith only [hb]
  intro i j
  apply Lp.ext
  filter_upwards [restrictDerivLp_apply_ae hSV (A i j),restrictDerivLp_apply_ae hSV (D i j),
    (hA i j).filter_mono (ae_mono (domainMeasure_le hSV)),
    (hD i j).filter_mono (ae_mono (domainMeasure_le hSV)),
    hcap.filter_mono (ae_mono (domainMeasure_le hSV)),hcollar] with x ha hd hax hdx hc hl
  have hlevel : (θ/Real.sqrt (n : ℝ))*‖Q‖ ≤
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ∧
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖ :=
    ⟨(hscale.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))).trans hl,hc⟩
  rw [ha,hd,hax,hdx,cappedRelativeLevelMatrixEntry,ite_eq_left hlevel]

theorem capped_relative_coefficients_uniform_elliptic_on_component_collar
    {n : ℕ} [Fact (0 < n)] {V S : Set (EuclideanSpace ℝ (Fin n))} (hSV : S ⊆ V)
    (W : WkpSpaceOn n 2 2 V)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (p ε L θ α0 k0 : ℝ) (hθ : 0 ≤ θ) (hk : θ ≤ k0)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hcap : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖)
    (hcollar : ∀ᵐ x ∂domainMeasure n S,
      k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖)
    (A D : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (hD : ∀ i j,(D i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*cappedRelativeLevelMatrixEntry p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    {α Λ : ℝ} (hDnorm : ∀ i j,‖D i j‖ ≤ Λ) (hDell : AEUniformlyElliptic D α) :
    (∀ i j,‖restrictDerivLp hSV (A i j)‖ ≤ Λ) ∧
      AEUniformlyElliptic (fun i j => restrictDerivLp hSV (A i j)) α := by
  have heq := capped_relative_coefficients_eq_on_component_gradient_collar hSV W Q
    p ε L θ α0 k0 hθ hk γ hcap hcollar A D hA hD
  constructor
  · intro i j
    rw [heq i j]
    exact (norm_restrictDerivLp_le hSV _).trans (hDnorm i j)
  · have hfun : (fun i j => restrictDerivLp hSV (A i j)) =
        (fun i j => restrictDerivLp hSV (D i j)) := funext (fun i => funext (fun j => heq i j))
    rw [hfun]
    exact hDell.restrict hSV


end WeightedCalderon.CriticalRegularity
