module

public import LinearizedSmoothRegularity
public import ClassicalNoncriticalEquation
public import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalHigherOrder
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness

/-! A genuine smooth representative of an H1 state has its literal
classical gradient as the weak gradient. Consequently the actual tested
linearized-tensor equation is the actual pointwise divergence equation.
This preserves every positive dimension, including dimension two; it
uses no conductivity-to-metric reduction. Reuse: PDEAtlas uniqueness of
weak derivatives / classical-to-weak identities, and the previously
proved fundamental-lemma bridge. New tensor bridge: Codex AI
Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions Gradient

variable {n : ℕ}

 theorem smooth_representative_gradient_ae
    (V : Set (Space n)) (hV : IsOpen V) (u : H¹(V)) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ 1 f V)
    (hrep : f =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM u : Space n → ℝ)) :
    (wkpGradientCLM u : Space n → Space n)
      =ᵐ[SobolevSpace.domainMeasure n V] gradient f := by
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n V, ∀ i : Fin n,
      wkpCoordinateCLM (singleDerivIndex n i) u x = PDE.partialDeriv i f x := by
    apply ae_all_iff.mpr
    intro i
    have hw := IsWkpOn.hasWeakDerivativeOn_list u.property [i] (by simp)
    have hc := hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiffOn hV hf [i] (by simp)
    have hbase : baseRepresentative u =ᵐ[SobolevSpace.domainMeasure n V] f := hrep.symm
    have hid := hw.congr_ae hbase Filter.EventuallyEq.rfl
    simpa only [wkpCoordinateCLM_apply,PDE.iteratedPartialDeriv] using!
      (hc.unique_ae hV hid).symm
  filter_upwards [wkpGradientCLM_apply_ae u,hrows] with x hx hrow
  ext i
  exact (hx i).trans ((hrow i).trans (PDE.gradient_apply_eq_partialDeriv f x i).symm)

 theorem classical_linearized_divergence_eq_zero_of_tested_tensor
    (V : Set (Space n)) (hV : IsOpen V) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hne : ∀ x ∈ V, a x ≠ 0)
    (u : H¹(V)) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hrep : f =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM u : Space n → ℝ))
    (htest : ∀ φ : TestFunctionOn n V,
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0) :
    ∀ x ∈ V, (∑ i : Fin n, PDE.partialDeriv i
      (fun y => fluxDerivative p (γ y) (a y) (gradient f y) i) x) = 0 := by
  let Ω : TopologicalSpace.Opens (Space n) := ⟨V,hV⟩
  let F : Space n → Space n := fun x => fluxDerivative p (γ x) (a x) (gradient f x)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F V :=
    (NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical V hV p γ a hγ ha hne).clm_apply
      (NonlinearRegularity.gradient_contDiffOn_infty V hV f hf)
  have hgrad := smooth_representative_gradient_ae V hV u f (hf.of_le (by simp)) hrep
  have hglobal (φ : SmoothTest Ω) :
      (∫ x : Space n, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
    let ψ : TestFunctionOn n V :=
      ⟨⟨(φ : Space n → ℝ),φ.contDiff,φ.hasCompactSupport,by simp⟩,φ.tsupport_subset⟩
    have hzero : (∫ x, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ
        ∂SobolevSpace.domainMeasure n V) = 0 := by
      calc
        _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
            gradient ψ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V := by
          apply integral_congr_ae
          filter_upwards [hgrad] with x hx
          rw [hx]
        _ = 0 := htest ψ
    have hrestrict : (∫ x in V, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ) =
        ∫ x, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hs : x ∉ tsupport (φ : Space n → ℝ) := fun hs => hx (φ.tsupport_subset hs)
      have hz : gradient (φ : Space n → ℝ) x = 0 := by
        simp only [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]
      rw [hz,inner_zero_right]
    exact hrestrict.symm.trans hzero
  have hw := Nonlinear.hasZeroWeakDivergenceOn_of_continuousOn_inner_tests
    Ω F hF.continuousOn hglobal
  have hFc (i : Fin n) : ContDiffOn ℝ 1 (fun x => F x i) V :=
    ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hF).of_le (by simp)
  exact Nonlinear.classical_component_divergence_eq_zero_of_weak V hV
    (fun i x => F x i) hFc hw

end WeightedCalderon.LinearizedLocal

end
