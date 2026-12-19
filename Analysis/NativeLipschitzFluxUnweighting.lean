module

public import CappedWeightRemoval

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

theorem weighted_vector_expNegativeTest_density {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) (q x : EuclideanSpace ℝ (Fin n)) :
    ⟪Real.exp (b x) • q,gradient (expNegativeTest b hb φ).1.toFun x⟫_ℝ=
      ⟪q,gradient φ.1.toFun x⟫_ℝ-⟪q,gradient b x⟫_ℝ * φ.1 x := by
  rw [expNegativeTest_gradient]
  simp only [real_inner_smul_left,inner_smul_right,inner_sub_right,smul_eq_mul]
  have he : Real.exp (b x)*Real.exp (-b x)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ = (Real.exp (b x)*Real.exp (-b x))*(⟪q,gradient φ.1.toFun x⟫_ℝ-⟪q,gradient b x⟫_ℝ * φ.1 x) := by ring
    _ = _ := by rw [he,one_mul]

theorem exists_actual_L2_unweighted_lipschitz_flux_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∫ x,⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=0) :
    ∃ f : DerivLp n 2 Ω,
      (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => ⟪J (wkpGradientCLM U x),gradient b x⟫_ℝ) ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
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
  have hcompact (φ : TestFunctionOn n Ω) :
      ⟪Q,wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω)⟫_ℝ=
        ⟪f,wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω)⟫_ℝ := by
    let ψ := expNegativeTest b hb φ
    obtain ⟨_,hz⟩ := hweak (testFunctionToH10 ψ)
    have hψRep : (wkpGradientCLM (testFunctionToH10 ψ : WkpSpaceOn n 1 2 Ω) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω] gradient ψ.1.toFun :=
      wkpGradientCLM_testFunctionToWkp_ae ψ
    have hφRep : (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω] gradient φ.1.toFun :=
      wkpGradientCLM_testFunctionToWkp_ae φ
    have hBaseRep : (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] φ.1.toFun :=
      baseCoordCLM_testFunction_apply_ae φ
    have hdensity : (fun x => ⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (testFunctionToH10 ψ : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ⟪Q x,wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) x⟫_ℝ-
          f x*wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) x := by
      filter_upwards [hQ,hf,hψRep,hφRep,
        hBaseRep] with x hQx hfx hψx hφx hbase
      rw [hψx,hφx,hbase,hQx,hfx]
      exact weighted_vector_expNegativeTest_density b hb φ (J (wkpGradientCLM U x)) x
    have hi1 := L2.integrable_inner (𝕜 := ℝ) Q
      (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))
    have hi2 := (real_L2_mul_integral f (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))).1
    have hz' := (integral_congr_ae hdensity).symm.trans hz
    rw [integral_sub hi1 hi2,← L2.inner_def,
      (real_L2_mul_integral f (wkpBaseCoordinateCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω))).2] at hz'
    exact sub_eq_zero.mp hz'
  let G : Wkp0SpaceOn n 1 2 Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) :=
    wkpGradientCLM.comp h10SubtypeL
  let B : Wkp0SpaceOn n 1 2 Ω →L[ℝ] DerivLp n 2 Ω := wkpBaseCoordinateCLM.comp h10SubtypeL
  have heq : (fun V : Wkp0SpaceOn n 1 2 Ω => ((innerSL ℝ Q).comp G) V)=
      fun V => ((innerSL ℝ f).comp B) V :=
    (denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
      ((innerSL ℝ Q).comp G).continuous ((innerSL ℝ f).comp B).continuous (funext fun φ => by
        simpa only [G,B,ContinuousLinearMap.comp_apply,innerSL_apply_apply,h10SubtypeL_apply,
          Function.comp_apply,testFunctionToH10Linear_coe_apply,testFunctionToH1Linear_apply,testFunctionToH10_coe]
            using hcompact φ)
  refine ⟨f,hf,?_⟩
  intro V
  have hV := congrFun heq V
  change ⟪Q,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)⟫_ℝ=
    ⟪f,wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω)⟫_ℝ at hV
  have hPair : (fun x => ⟪Q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
    filter_upwards [hQ] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))).congr hPair,?_⟩
  rw [← integral_congr_ae hPair,← L2.inner_def,hV]
  exact (real_L2_mul_integral f (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω))).2.symm


end WeightedCalderon.CriticalRegularity
