module

public import UniformTestForcing

/-! True local compact DJ forcing paired with arbitrary ambient compact
tests, and its actual ambient L2 source and flux. Smoothness is needed only
on the regular region containing the compact test support. All functions
are genuine global smooth compact functions, even when the tensor is
unbounded or singular elsewhere in the ambient domain.
Author: Codex AI. Reuses the actual compact-test
integration-by-parts proof with the common global test space, retaining
its pinned Mathlib/PDEAtlas attribution. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ}

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R Ω : Set (Space n)) (hR : IsOpen R) (hΩ : IsOpen Ω) (hRΩ : R ⊆ Ω)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ R) (ha : ContDiffOn ℝ ∞ a R)
    (hne : ∀ x ∈ R, a x ≠ 0)

/-- Genuine L2 forcing in the ambient domain, with compact support in R. -/
def localDJForcingLp (φ : TestFunctionOn n R) : DerivLp n 2 Ω :=
  let f := uniformTestForcing R hR p γ a hγ ha hne φ
  let hm : MemLp (f : Space n → ℝ) 2 (SobolevSpace.domainMeasure n Ω) :=
    f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  hm.toLp (f : Space n → ℝ)

 theorem localDJForcingLp_ae (φ : TestFunctionOn n R) :
    (localDJForcingLp R Ω hR p γ a hγ ha hne φ : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω]
        (uniformTestForcing R hR p γ a hγ ha hne φ : Space n → ℝ) :=
  ((uniformTestForcing R hR p γ a hγ ha hne φ).contDiff.continuous.memLp_of_hasCompactSupport
    (uniformTestForcing R hR p γ a hγ ha hne φ).hasCompactSupport).coeFn_toLp

/-- The actual compact flux in ambient L2; no ambient tensor cap is needed. -/
def localDJFluxLp (φ : TestFunctionOn n R) :
    Lp (Space n) 2 (SobolevSpace.domainMeasure n Ω) :=
  let hm : MemLp (uniformTestFlux p γ a φ) 2 (SobolevSpace.domainMeasure n Ω) :=
    (uniformTestFlux_smooth_compact R hR p γ a hγ ha hne φ).1.continuous.memLp_of_hasCompactSupport
      (uniformTestFlux_smooth_compact R hR p γ a hγ ha hne φ).2
  hm.toLp (uniformTestFlux p γ a φ)

 theorem localDJFluxLp_ae (φ : TestFunctionOn n R) :
    (localDJFluxLp R Ω hR p γ a hγ ha hne φ : Space n → Space n)
      =ᵐ[SobolevSpace.domainMeasure n Ω] uniformTestFlux p γ a φ :=
  ((uniformTestFlux_smooth_compact R hR p γ a hγ ha hne φ).1.continuous.memLp_of_hasCompactSupport
    (μ := SobolevSpace.domainMeasure n Ω)
    (uniformTestFlux_smooth_compact R hR p γ a hγ ha hne φ).2).coeFn_toLp

 theorem uniformTestForcing_pairing_ambient (φ : TestFunctionOn n R)
    (ψ : TestFunctionOn n Ω) :
    (∫ x : Space n, uniformTestForcing R hR p γ a hγ ha hne φ x * ψ.1.toFun x) =
      ∫ x : Space n, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ := by
  let W : TopologicalSpace.Opens (Space n) := ⊤
  let Fi : Fin n → SmoothTest W := fun i ↦
    { toFun := fun x ↦ uniformTestFlux p γ a φ x i
      contDiff' := (uniformFluxTest R hR p γ a hγ ha hne φ i).contDiff
      hasCompactSupport' := (uniformFluxTest R hR p γ a hγ ha hne φ i).hasCompactSupport
      tsupport_subset' := subset_univ _ }
  let ψt : SmoothTest W := ⟨ψ.1.toFun,ψ.1.contDiff,ψ.1.hasCompactSupport,subset_univ _⟩
  let G : SmoothTest W := -∑ i : Fin n, derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)
  have hG (x : Space n) : G x = uniformTestForcing R hR p γ a hγ ha hne φ x := by
    simp only [G,FunLike.coe_neg,Pi.neg_apply,FunLike.coe_sum,Finset.sum_apply,
      derivative_apply,uniformTestForcing_apply]
    rfl
  have hpair (i : Fin n) :
      pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψt =
        -pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψt) := by
    have hi := pairing_derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i) ψt
    linarith
  calc
    _ = pairing G ψt := by unfold pairing; simp only [hG]; rfl
    _ = -(∑ i : Fin n, pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψt) := by
      change pairing (-∑ i : Fin n, derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψt = _
      rw [pairing_neg_left,pairing_sum_left]
    _ = ∑ i : Fin n, pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψt) := by
      simp_rw [hpair]
      rw [Finset.sum_neg_distrib,neg_neg]
    _ = ∫ x : Space n, ∑ i : Fin n, Fi i x * derivative (EuclideanSpace.single i (1 : ℝ)) ψt x :=
      (integral_finsetSum _ (fun i _ ↦ pairing_integrable (Fi i)
        (derivative (EuclideanSpace.single i (1 : ℝ)) ψt))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have hi : ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ =
          ∑ i : Fin n, uniformTestFlux p γ a φ x i * gradient ψ.1.toFun x i := by
        simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
      rw [hi]
      apply Finset.sum_congr rfl
      intro i _
      rw [derivative_apply,PDE.gradient_apply_eq_partialDeriv]
      rfl

include hRΩ in
 theorem localDJForcing_tested_ambient (φ : TestFunctionOn n R) (ψ : TestFunctionOn n Ω) :
    (∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, localDJForcingLp R Ω hR p γ a hγ ha hne φ x * ψ.1.toFun x
        ∂SobolevSpace.domainMeasure n Ω := by
  have hleft : (∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [uniformTestFlux_zero_off p γ a φ x (fun h ↦ hx (hRΩ (φ.2 h)))]
    simp
  have hright : (∫ x, uniformTestForcing R hR p γ a hγ ha hne φ x * ψ.1.toFun x
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, uniformTestForcing R hR p γ a hγ ha hne φ x * ψ.1.toFun x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.2 h)),mul_zero]
  calc
    _ = ∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ := hleft
    _ = ∫ x, uniformTestForcing R hR p γ a hγ ha hne φ x * ψ.1.toFun x :=
      (uniformTestForcing_pairing_ambient R Ω hR p γ a hγ ha hne φ ψ).symm
    _ = ∫ x, uniformTestForcing R hR p γ a hγ ha hne φ x * ψ.1.toFun x
        ∂SobolevSpace.domainMeasure n Ω := hright.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [localDJForcingLp_ae R Ω hR p γ a hγ ha hne φ] with x hx
      rw [hx]

end WeightedCalderon.GreenSource
