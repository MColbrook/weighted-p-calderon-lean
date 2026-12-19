module

public import UniformLocalSource
public import LinearizedSmoothRegularity

/-! Concrete H1 readout, true compact-test equation and smooth interior
representatives for the constructed unshifted DJ source inverse.  The
coefficient realization, Lax-Milgram map and all-order regularity are
proved in the imports.  Smooth forcing is an actual representative of
the L2 datum. No smooth-solution or Green-kernel witness is an input.
New bridge: Codex AI; the tensor test-gradient
and PDEAtlas regularity bridges are attributed to Codex AI
Codex AI and their recorded upstream proofs. -/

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
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}
variable (Ω : Set (Space n)) (hn : 0 < n) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

/-- The same actual zero-trace solution, read as an H1 graph. -/
def uniformDJSourceH1 : DerivLp n 2 Ω →L[ℝ] H¹(Ω) :=
  h10SubtypeL.comp (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi)

 theorem uniformDJSourceH1_value_symmetry (F G : DerivLp n 2 Ω) :
    ⟪wkpBaseCoordinateCLM
      (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F), G⟫_ℝ =
      ⟪F, wkpBaseCoordinateCLM
        (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
          hγ ha hlo hhi halo hahi G)⟫_ℝ :=
  uniformDJSource_value_symmetry Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F G

 theorem uniformDJSourceH1_tested (F : DerivLp n 2 Ω) (φ : TestFunctionOn n Ω) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F) x), gradient φ.1.toFun x⟫_ℝ)
      (SobolevSpace.domainMeasure n Ω) ∧
    (∫ x, ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F) x), gradient φ.1.toFun x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n Ω := by
  let S := uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  let W : H¹₀(Ω) := testFunctionToH10 φ
  have hw := uniformDJSource_weak Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F W
  have hgrad := LinearizedLocal.testFunction_gradient_ae hΩ φ
  have heq : (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
      wkpGradientCLM W.val x⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
        gradient φ.1.toFun x⟫_ℝ := by
    filter_upwards [hgrad] with x hx
    rw [hx]
  refine ⟨hw.1.congr heq, ?_⟩
  calc
    _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
        wkpGradientCLM W.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω :=
      (integral_congr_ae heq).symm
    _ = ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂SobolevSpace.domainMeasure n Ω := hw.2
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [baseCoordCLM_testFunction_apply_ae φ] with x hx
      change F x * baseCoordCLM (testFunctionToH10 φ) x = _
      rw [hx]

 theorem uniformDJSource_exists_smooth_representative
    (F : DerivLp n 2 Ω) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    (hF : (F : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Ω] f) :
    ∃ v : Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧
      v =ᵐ[SobolevSpace.domainMeasure n Ω]
        (wkpBaseCoordinateCLM (uniformDJSourceH1 Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
          hγ ha hlo hhi halo hahi F) : Space n → ℝ) := by
  apply LinearizedLocal.exists_smooth_representative_of_tested_tensor Ω hΩ p c C δ N hp
    hc hC hδ hN γ a hγ ha hlo hhi halo hahi F f hf hF
  intro φ
  exact (uniformDJSourceH1_tested Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F φ).2

end WeightedCalderon.GreenSource
end
