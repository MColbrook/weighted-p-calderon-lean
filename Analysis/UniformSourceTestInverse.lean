module

public import UniformTestForcing

/-! Actual action of the constructed unshifted source inverse on the
literal negative divergence of a genuine compact smooth test. The forcing
is globally smooth compact even when coefficients have arbitrary values
outside the regular open region. The actual compact-test integration by
parts and proved H10 density give the all-H10 equation, and true coercive
uniqueness gives S f_phi = phi. Every continuous representative therefore
agrees with phi pointwise on the actual domain. No inverse-action or
point-source-law certificate is assumed.
Author: Codex AI; all imported analytic proofs retain
their actual Mathlib/PDEAtlas and AI author attribution. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ}

/-- The actual L2 negative-divergence forcing of a test; noncriticality is
derived from the displayed positive lower band, not added as a field. -/
def uniformDJForcingLp (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p δ : ℝ) (hδ : 0 < δ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (φ : TestFunctionOn n Ω) : DerivLp n 2 Ω :=
  uniformTestForcingLp Ω hΩ p γ a hγ ha
    (fun x hx ↦ norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ

 theorem uniformDJForcingLp_ae (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p δ : ℝ) (hδ : 0 < δ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (φ : TestFunctionOn n Ω) :
    (uniformDJForcingLp Ω hΩ p δ hδ γ a hγ ha halo φ : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x ↦ -∑ i : Fin n, PDE.partialDeriv i
        (fun y ↦ fluxDerivative p (γ y) (a y) (gradient φ.1.toFun y) i) x := by
  let hnz : ∀ x ∈ Ω, a x ≠ 0 :=
    fun x hx ↦ norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))
  refine (uniformTestForcingLp_ae Ω hΩ p γ a hγ ha hnz φ).trans ?_
  filter_upwards with x
  exact uniformTestForcing_apply Ω hΩ p γ a hγ ha hnz φ x

section Inverse

variable (Ω : Set (Space n)) (hn : 0 < n) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

 theorem uniformDJSource_test_inverse (φ : TestFunctionOn n Ω) :
    uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi (uniformDJForcingLp Ω hΩ p δ hδ γ a hγ ha halo φ) =
        testFunctionToH10 φ := by
  let hnz : ∀ x ∈ Ω, a x ≠ 0 :=
    fun x hx ↦ norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))
  let F := uniformTestForcingLp Ω hΩ p γ a hγ ha hnz φ
  let A := LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hAe := LinearizedLocal.coefficientLp_ae Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hEll := LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi hp
  have htest (ψ : TestFunctionOn n Ω) :
      (∫ x, ⟪fluxDerivative p (γ x) (a x)
        (wkpGradientCLM (testFunctionToH10 φ : H¹(Ω)) x), gradient ψ.1.toFun x⟫_ℝ
        ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x, F x * ψ.1.toFun x ∂SobolevSpace.domainMeasure n Ω := by
    calc
      _ = ∫ x, ⟪uniformTestFlux p γ a φ x, gradient ψ.1.toFun x⟫_ℝ
          ∂SobolevSpace.domainMeasure n Ω := by
        apply integral_congr_ae
        filter_upwards [LinearizedLocal.testFunction_gradient_ae hΩ φ] with x hx
        rw [hx]
        rfl
      _ = _ := uniformTestForcing_tested Ω hΩ p γ a hγ ha hnz φ ψ
  have hweak := LinearizedLocal.interior_weak_of_tested_tensor hΩ p γ a A hAe F
    (testFunctionToH10 φ : H¹(Ω)) htest
  exact (matrixDirichletSource_unique hn hΩb A hEll F (testFunctionToH10 φ) hweak.2).symm

 theorem uniformDJSource_test_base_ae (φ : TestFunctionOn n Ω) :
    (wkpBaseCoordinateCLM (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi (uniformDJForcingLp Ω hΩ p δ hδ γ a hγ ha halo φ)) : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] φ.1.toFun := by
  have heq := uniformDJSource_test_inverse Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi φ
  change (wkpBaseCoordinateCLM
    (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi (uniformDJForcingLp Ω hΩ p δ hδ γ a hγ ha halo φ)).val : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] φ.1.toFun
  rw [heq]
  exact baseCoordCLM_testFunction_apply_ae φ

/-- Any genuine continuous source readout of that inverse is the original
compact test at every point of the domain, including the eventual pole. -/
 theorem uniformDJSource_test_reading_eq (φ : TestFunctionOn n Ω)
    (v : Space n → ℝ) (hv : ContinuousOn v Ω)
    (hrep : v =ᵐ[SobolevSpace.domainMeasure n Ω]
      (wkpBaseCoordinateCLM (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi (uniformDJForcingLp Ω hΩ p δ hδ γ a hγ ha halo φ)) : Space n → ℝ)) :
    EqOn v φ.1.toFun Ω := by
  have heq := hrep.trans (uniformDJSource_test_base_ae Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi φ)
  exact Measure.eqOn_open_of_ae_eq heq hΩ hv φ.1.contDiff.continuous.continuousOn

end Inverse

end WeightedCalderon.GreenSource
end
