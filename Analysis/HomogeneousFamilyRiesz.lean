module

public import HomogeneousFamilyEvaluation
public import SupportedL2Source

/-! A genuine L2 Riesz row for evaluating an actual linear family of
homogeneous tensor solutions. The output pairs with every actual L2
source, its product is genuinely integrable, and its integral is the
value of every smooth representative of the resulting solution.
The literal homogeneous PDE for the family remains displayed; the
actual compact-source inverse instantiation is a downstream theorem.
This alone does not assert a global Green kernel or diagonal singularity.
Reuse: Mathlib Hilbert Riesz/L2 integrals. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} [NeZero n]

 theorem exists_homogeneous_family_riesz_row
    (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (K : Set (Space n)) (E : DerivLp n 2 K →L[ℝ] H¹(V))
    (hE : ∀ F : DerivLp n 2 K, ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (E F) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0)
    (x : Space n) (hx : x ∈ V) :
    ∃ G : DerivLp n 2 K, ∀ (F : DerivLp n 2 K) (f : Space n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f V →
      f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E F) : Space n → ℝ) →
      Integrable (fun y => G y * F y) (SobolevSpace.domainMeasure n K) ∧
        (∫ y, G y * F y ∂SobolevSpace.domainMeasure n K) = f x := by
  obtain ⟨e,he⟩ := exists_homogeneous_family_evaluation V hV p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi E hE x hx
  let G : DerivLp n 2 K := (InnerProductSpace.toDual ℝ (DerivLp n 2 K)).symm e
  refine ⟨G,?_⟩
  intro F f hf hfrep
  have hpair : ⟪G,F⟫_ℝ = f x := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact he F f hf hfrep
  have heq : (fun y => ⟪G y,F y⟫_ℝ) =ᵐ[SobolevSpace.domainMeasure n K]
      fun y => G y * F y := .of_forall fun y => by
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) G F).congr heq,?_⟩
  rw [L2.inner_def] at hpair
  exact (integral_congr_ae heq).symm.trans hpair

end WeightedCalderon.LinearizedLocal

end
