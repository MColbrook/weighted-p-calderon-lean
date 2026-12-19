module

public import NativeLipschitzFluxUnweighting
public import ActualNativeH10ExpNegativeTest

/-!
# Actual H1 logarithmic unweighting for any genuine Lipschitz flux vanishing at zero

The actual L2 flux and scalar forcing Db dot J(DU) are constructed directly
from an H1 state, global Lipschitz continuity and J(0)=0. Genuine compact
exp(-b) tests, their actual Frechet gradients and H10 test density derive
the autonomous equation -div J(DU)=Db dot J(DU), including integrability
and the exact positive source sign. No H2, smooth unknown, forcing graph
or unweighted-equation certificate is a premise. No finite-measure or
boundary regularity assumption is needed.
Reuse: actual logarithmic test calculus and density from CappedWeightRemoval,
PDEAtlas Team Apache-2.0 native graph/test proofs, and Mathlib Lp/Hilbert
pairings. This generic proof is authored by Codex AI
for the actual boundary H2 conversion; it is separate from the frozen
original regular-set smoothness packet.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_actual_local_L2_unweighted_lipschitz_flux_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (B : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0) →
      Integrable (fun x => ⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∫ x,⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=0) :
    ∃ f : DerivLp n 2 Ω,
      (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ) ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0) →
        Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
          (domainMeasure n Ω) ∧
        (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
          ∫ x,f x*wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω := by
  have hGrowth (z : EuclideanSpace ℝ (Fin n)) : ‖J z‖ ≤ (C : ℝ)*‖z‖ := by
    simpa only [hJ0,sub_zero] using hLip.norm_sub_le z 0
  have hJmem : MemLp (fun x => J (wkpGradientCLM U x)) 2 (domainMeasure n Ω) := by
    apply ((Lp.memLp (wkpGradientCLM U)).norm.const_mul (C : ℝ)).mono'
      (hLip.continuous.comp_aestronglyMeasurable (Lp.memLp (wkpGradientCLM U)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => hGrowth (wkpGradientCLM U x))
  let Q : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) := hJmem.toLp _
  have hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      fun x => J (wkpGradientCLM U x) := hJmem.coeFn_toLp
  obtain ⟨_,D,_,hD,hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  have hgb : Continuous (gradient b) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ b x))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hb.continuous_fderiv (by simp))
  have hfmem := inner_memLp_two_of_bounded_right hJmem hgb.aestronglyMeasurable D hD
    (Filter.Eventually.of_forall (fun x => (hbound x).2))
  let f : DerivLp n 2 Ω := hfmem.toLp (fun x => ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ)
  have hf : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ := hfmem.coeFn_toLp
  refine ⟨f,hf,?_⟩
  intro V hVs
  obtain ⟨W,_,hWgrad,hWsupport⟩ := exists_actual_native_H10_exp_negative_test hΩ hΩb b hb V
  obtain ⟨_,hz⟩ := hweak W (hWsupport B hVs)
  have hdensity : (fun x => ⟪Real.exp (b x) • J (wkpGradientCLM U x),
      wkpGradientCLM (W : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪Q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ-
        f x*wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) x := by
    filter_upwards [hQ,hf,hWgrad] with x hQx hfx hWx
    rw [hWx,hQx,hfx]
    simp only [real_inner_smul_left,inner_smul_right,inner_sub_right,smul_eq_mul]
    have he : Real.exp (b x)*Real.exp (-b x)=1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = (Real.exp (b x)*Real.exp (-b x))*
        (⟪J (wkpGradientCLM U x),wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ-
          ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ *baseCoordCLM V x) := by ring
      _ = _ := by rw [he,one_mul]; rfl
  have hi1 := L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))
  have hi2 := (real_L2_mul_integral f (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω))).1
  have hz' := (integral_congr_ae hdensity).symm.trans hz
  rw [integral_sub hi1 hi2,← L2.inner_def,
    (real_L2_mul_integral f (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω))).2] at hz'
  have hV := sub_eq_zero.mp hz'
  have hPair : (fun x => ⟪Q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
    filter_upwards [hQ] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))).congr hPair,?_⟩
  rw [← integral_congr_ae hPair,← L2.inner_def,hV]
  exact (real_L2_mul_integral f (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω))).2.symm


end WeightedCalderon.CriticalRegularity
