module

public import LocalTestForcing
public import SingularH10Source

/-! A true compact regular-region test solves the global constrained
singular source problem for its literal negative DJ divergence. The flux
itself is genuinely global smooth compact and hence L2; density extends
its continuous pairing to every actual H10 test. No global upper tensor
bound is assumed. The literal critical-set constraint and finite energy
are proved, so actual constrained uniqueness gives S f_phi = phi.
Author: Codex AI. Reuses the actual singular source
construction by Codex AI, pinned Mathlib L2 inner
products and attributed PDEAtlas H10 test density. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ}

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same genuine smooth compact test with its ambient support proof. -/
def regularTestAmbient (R Ω : Set (Space n)) (hRΩ : R ⊆ Ω)
    (φ : TestFunctionOn n R) : TestFunctionOn n Ω := ⟨φ.1,φ.2.trans hRΩ⟩

 theorem localDJForcing_H10 (R Ω : Set (Space n)) (hR : IsOpen R) (hΩ : IsOpen Ω)
    (hRΩ : R ⊆ Ω) (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn n R) (W : H¹₀(Ω)) :
    Integrable (fun x ↦ ⟪uniformTestFlux p γ a φ x,wkpGradientCLM W.val x⟫_ℝ)
      (SobolevSpace.domainMeasure n Ω) ∧
      (∫ x, ⟪uniformTestFlux p γ a φ x,wkpGradientCLM W.val x⟫_ℝ
        ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x, localDJForcingLp R Ω hR p γ a hγ ha hne φ x * wkpBaseCoordinateCLM W.val x
          ∂SobolevSpace.domainMeasure n Ω := by
  let J := localDJFluxLp R Ω hR p γ a hγ ha hne φ
  let F := localDJForcingLp R Ω hR p γ a hγ ha hne φ
  let L : H¹₀(Ω) →L[ℝ] ℝ := (innerSL ℝ J).comp (wkpGradientCLM.comp h10SubtypeL)
  let M : H¹₀(Ω) →L[ℝ] ℝ := (innerSL ℝ F).comp baseCoordCLM
  have htest : (L : H¹₀(Ω) → ℝ) ∘ testFunctionToH10Linear =
      (M : H¹₀(Ω) → ℝ) ∘ testFunctionToH10Linear := by
    funext ψ
    change ⟪J,wkpGradientCLM (testFunctionToH10 ψ).val⟫_ℝ = ⟪F,baseCoordCLM (testFunctionToH10 ψ)⟫_ℝ
    rw [MeasureTheory.L2.inner_def,inner_base_testFunction_eq_integral]
    calc
      _ = ∫ x, ⟪uniformTestFlux p γ a φ x,gradient ψ.1.toFun x⟫_ℝ
          ∂SobolevSpace.domainMeasure n Ω := by
        apply integral_congr_ae
        filter_upwards [localDJFluxLp_ae R Ω hR p γ a hγ ha hne φ,
          LinearizedLocal.testFunction_gradient_ae hΩ ψ] with x hxJ hxψ
        rw [hxJ,hxψ]
      _ = _ := localDJForcing_tested_ambient R Ω hR hRΩ p γ a hγ ha hne φ ψ
  have hEq := (denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer L.continuous M.continuous htest
  have hW := congrFun hEq W
  change ⟪J,wkpGradientCLM W.val⟫_ℝ = ⟪F,baseCoordCLM W⟫_ℝ at hW
  have hInt := (MeasureTheory.L2.integrable_inner J (wkpGradientCLM W.val)).congr
    ((localDJFluxLp_ae R Ω hR p γ a hγ ha hne φ).mono (fun x hx ↦ congrArg (fun z ↦ ⟪z,wkpGradientCLM W.val x⟫_ℝ) hx))
  refine ⟨hInt,?_⟩
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at hW
  calc
    _ = ∫ x, ⟪J x,wkpGradientCLM W.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω := by
      apply integral_congr_ae
      filter_upwards [localDJFluxLp_ae R Ω hR p γ a hγ ha hne φ] with x hx
      rw [hx]
    _ = ∫ x, ⟪F x,baseCoordCLM W x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω := hW
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [RCLike.inner_apply,conj_trivial,mul_comm]
      rfl

 theorem regularTestAmbient_critical (R Ω : Set (Space n)) (hΩ : IsOpen Ω) (hRΩ : R ⊆ Ω)
    (a : Space n → Space n) (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn n R) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, a x = 0 →
      wkpGradientCLM (testFunctionToH10 (regularTestAmbient R Ω hRΩ φ)).val x = 0 := by
  filter_upwards [LinearizedLocal.testFunction_gradient_ae hΩ (regularTestAmbient R Ω hRΩ φ)] with x hx hzero
  rw [hx]
  have hout : x ∉ tsupport φ.1.toFun := fun h ↦ hne x (φ.2 h) hzero
  have hd : fderiv ℝ φ.1.toFun x = 0 := fderiv_of_notMem_tsupport ℝ hout
  change gradient φ.1.toFun x = 0
  rw [gradient,hd,map_zero]

 theorem regularTestAmbient_sourceSolution {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRΩ : R ⊆ D.carrier) (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0) (φ : TestFunctionOn (m+1) R) :
    SingularSource.IsH10SourceSolution D p γ a
      (localDJForcingLp R (D.carrier : Set (Space (m+1))) hR p γ a hγ ha hne φ)
      (testFunctionToH10 (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ)) := by
  let U := testFunctionToH10 (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ)
  have hgrad := LinearizedLocal.testFunction_gradient_ae D.carrier.isOpen
    (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ)
  have hpair (W : H¹₀((D.carrier : Set (Space (m+1))))) :
      (fun x ↦ ⟪wkpGradientCLM U.val x,fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
        =ᵐ[domainMeasure D.carrier]
          fun x ↦ ⟪uniformTestFlux p γ a φ x,wkpGradientCLM W.val x⟫_ℝ := by
    filter_upwards [hgrad] with x hx
    rw [fluxDerivative_symmetric,real_inner_comm]
    rw [hx]
    rfl
  have hsource (W : H¹₀((D.carrier : Set (Space (m+1))))) :=
    localDJForcing_H10 R (D.carrier : Set (Space (m+1))) hR D.carrier.isOpen hRΩ p γ a hγ ha hne φ W
  refine ⟨regularTestAmbient_critical R _ D.carrier.isOpen hRΩ a hne φ,
    (hsource U).1.congr (hpair U).symm,?_⟩
  intro W hcW hQW
  refine ⟨(hsource W).1.congr (hpair W).symm,?_⟩
  exact (integral_congr_ae (hpair W)).trans (hsource W).2

end WeightedCalderon.GreenSource
