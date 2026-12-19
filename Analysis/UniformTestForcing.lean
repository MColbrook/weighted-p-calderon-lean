module

public import UniformLocalSourceSmooth
public import SupportedSmoothExtension
public import CompactTestCalculus

/-! True compact-test forcing for the original DJ tensor, including
arbitrary coefficient values outside the open regular region. The actual
flux vanishes off the test's compact support. Local smoothness and zero
germs prove its global smoothness; the actual negative divergence is a
genuine smooth compact test and has a genuine L2 source class. Compact
integration by parts proves its literal tensor equation. No operator
inverse action, regularity witness or point-source law is an input.
New bridge: Codex AI. Reuses the attributed actual
DJ smoothness, supported zero-extension, compact-test derivative and
Mathlib integration-by-parts proofs. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ} {Ω : Set (Space n)}

/-- The actual Frechet tensor applied to the actual gradient of the test. -/
def uniformTestFlux (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (φ : TestFunctionOn n Ω) (x : Space n) : Space n :=
  fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)

 theorem uniformTestFlux_zero_off (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (φ : TestFunctionOn n Ω) (x : Space n) (hx : x ∉ tsupport φ.1.toFun) :
    uniformTestFlux p γ a φ x = 0 := by
  have hd : fderiv ℝ φ.1.toFun x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have hg : gradient φ.1.toFun x = 0 := by rw [gradient,hd,map_zero]
  simp only [uniformTestFlux,hg,map_zero]

 theorem uniformTestFluxComponent_tsupport_subset
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (φ : TestFunctionOn n Ω) (i : Fin n) :
    tsupport (fun x ↦ uniformTestFlux p γ a φ x i) ⊆ tsupport φ.1.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hout
  apply hx
  change uniformTestFlux p γ a φ x i = 0
  rw [uniformTestFlux_zero_off p γ a φ x hout]
  rfl

variable (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0)

include hΩ hγ ha hne

 theorem uniformTestFlux_smooth_compact (φ : TestFunctionOn n Ω) :
    ContDiff ℝ ∞ (uniformTestFlux p γ a φ) ∧ HasCompactSupport (uniformTestFlux p γ a φ) := by
  have hDJ := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical Ω hΩ p γ a hγ ha hne
  have hgrad := NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ φ.1.toFun φ.1.contDiff.contDiffOn
  have hlocal : ContDiffOn ℝ ∞ (uniformTestFlux p γ a φ) Ω := hDJ.clm_apply hgrad
  exact BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact Ω (tsupport φ.1.toFun)
    hΩ φ.1.hasCompactSupport φ.2 _ hlocal (uniformTestFlux_zero_off p γ a φ)

/-- The same actual tensor-flux coordinate, with its proved support/smoothness. -/
def uniformFluxTest (φ : TestFunctionOn n Ω) (i : Fin n) : SmoothTest ⟨Ω,hΩ⟩ where
  toFun := fun x ↦ uniformTestFlux p γ a φ x i
  contDiff' := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (uniformTestFlux_smooth_compact Ω hΩ p γ a hγ ha hne φ).1
  hasCompactSupport' := φ.1.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (uniformTestFluxComponent_tsupport_subset p γ a φ i)
  tsupport_subset' := (uniformTestFluxComponent_tsupport_subset p γ a φ i).trans φ.2

 theorem uniformFluxTest_coe (φ : TestFunctionOn n Ω) (i : Fin n) :
    (uniformFluxTest Ω hΩ p γ a hγ ha hne φ i : Space n → ℝ) =
      fun x ↦ uniformTestFlux p γ a φ x i := rfl

/-- The true negative divergence, expressed through actual compact derivatives. -/
def uniformTestForcing (φ : TestFunctionOn n Ω) : SmoothTest ⟨Ω,hΩ⟩ :=
  -∑ i : Fin n, derivative (EuclideanSpace.single i (1 : ℝ))
    (uniformFluxTest Ω hΩ p γ a hγ ha hne φ i)

 theorem uniformTestForcing_apply (φ : TestFunctionOn n Ω) (x : Space n) :
    uniformTestForcing Ω hΩ p γ a hγ ha hne φ x =
      -∑ i : Fin n, PDE.partialDeriv i (fun y ↦ uniformTestFlux p γ a φ y i) x := by
  simp only [uniformTestForcing,FunLike.coe_neg,Pi.neg_apply,FunLike.coe_sum,
    Finset.sum_apply,derivative_apply,uniformFluxTest_coe,PDE.partialDeriv]

 theorem uniformTestForcing_tsupport_subset (φ : TestFunctionOn n Ω) :
    tsupport (uniformTestForcing Ω hΩ p γ a hγ ha hne φ : Space n → ℝ) ⊆
      tsupport φ.1.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hout
  apply hx
  rw [uniformTestForcing_apply]
  have hd (i : Fin n) : PDE.partialDeriv i (fun y ↦ uniformTestFlux p γ a φ y i) x = 0 := by
    change (fderiv ℝ (fun y ↦ uniformTestFlux p γ a φ y i) x)
      (EuclideanSpace.single i (1 : ℝ)) = 0
    rw [fderiv_of_notMem_tsupport ℝ
      (fun h ↦ hout (uniformTestFluxComponent_tsupport_subset p γ a φ i h))]
    rfl
  simp only [hd,Finset.sum_const_zero,neg_zero]

/-- A genuine L2 source, with the original negative-divergence representative. -/
def uniformTestForcingLp (φ : TestFunctionOn n Ω) : DerivLp n 2 Ω :=
  let f := uniformTestForcing Ω hΩ p γ a hγ ha hne φ
  let hm : MemLp (f : Space n → ℝ) 2 (SobolevSpace.domainMeasure n Ω) :=
    f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  hm.toLp (f : Space n → ℝ)

 theorem uniformTestForcingLp_ae (φ : TestFunctionOn n Ω) :
    (uniformTestForcingLp Ω hΩ p γ a hγ ha hne φ : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω]
      (uniformTestForcing Ω hΩ p γ a hγ ha hne φ : Space n → ℝ) :=
  ((uniformTestForcing Ω hΩ p γ a hγ ha hne φ).contDiff.continuous.memLp_of_hasCompactSupport
    (uniformTestForcing Ω hΩ p γ a hγ ha hne φ).hasCompactSupport).coeFn_toLp

 theorem uniformTestForcing_pairing (φ : TestFunctionOn n Ω) (ψ : SmoothTest ⟨Ω,hΩ⟩) :
    (∫ x : Space n, uniformTestForcing Ω hΩ p γ a hγ ha hne φ x * ψ x) =
      ∫ x : Space n, ⟪uniformTestFlux p γ a φ x, gradient (ψ : Space n → ℝ) x⟫_ℝ := by
  let Fi := uniformFluxTest Ω hΩ p γ a hγ ha hne φ
  have hpair (i : Fin n) :
      pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ =
        -pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψ) := by
    have hi := pairing_derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i) ψ
    linarith
  calc
    _ = -(∑ i : Fin n, pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ) := by
      change pairing (-∑ i : Fin n, derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ = _
      rw [pairing_neg_left,pairing_sum_left]
    _ = ∑ i : Fin n, pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψ) := by
      simp_rw [hpair]
      rw [Finset.sum_neg_distrib,neg_neg]
    _ = ∫ x : Space n, ∑ i : Fin n, Fi i x * derivative (EuclideanSpace.single i (1 : ℝ)) ψ x :=
      (integral_finsetSum _ (fun i _ ↦ pairing_integrable (Fi i)
        (derivative (EuclideanSpace.single i (1 : ℝ)) ψ))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have hi : ⟪uniformTestFlux p γ a φ x, gradient (ψ : Space n → ℝ) x⟫_ℝ =
          ∑ i : Fin n, uniformTestFlux p γ a φ x i * gradient (ψ : Space n → ℝ) x i := by
        simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
      rw [hi]
      apply Finset.sum_congr rfl
      intro i _
      rw [derivative_apply,PDE.gradient_apply_eq_partialDeriv]
      rfl

 theorem uniformTestForcing_tested (φ ψ : TestFunctionOn n Ω) :
    (∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, uniformTestForcingLp Ω hΩ p γ a hγ ha hne φ x * ψ.1.toFun x
        ∂SobolevSpace.domainMeasure n Ω := by
  let ψt : SmoothTest ⟨Ω,hΩ⟩ := ⟨ψ.1.toFun,ψ.1.contDiff,ψ.1.hasCompactSupport,ψ.2⟩
  let f := uniformTestForcing Ω hΩ p γ a hγ ha hne φ
  have hleft : (∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [uniformTestFlux_zero_off p γ a φ x (fun h ↦ hx (φ.2 h))]
    simp
  have hright : (∫ x, f x * ψ.1.toFun x ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, f x * ψ.1.toFun x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : ψ.1.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.2 h))
    rw [hz,mul_zero]
  calc
    _ = ∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ := hleft
    _ = ∫ x, f x * ψ.1.toFun x := (uniformTestForcing_pairing Ω hΩ p γ a hγ ha hne φ ψt).symm
    _ = ∫ x, f x * ψ.1.toFun x ∂SobolevSpace.domainMeasure n Ω := hright.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [uniformTestForcingLp_ae Ω hΩ p γ a hγ ha hne φ] with x hx
      rw [hx]

end WeightedCalderon.GreenSource
end
