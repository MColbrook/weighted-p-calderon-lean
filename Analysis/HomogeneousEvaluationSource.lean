module

public import HilbertReadoutExtension
public import HomogeneousFamilyEvaluation

/-! A true local L2 source for point evaluation of an actual homogeneous
inverse family. The readout is controlled by its actual local L2 value,
not by a supplied evaluation certificate. Dense-range extension on the
closure of that actual image and Hilbert Riesz construct one L2 source
which evaluates every member of the family. Actual elliptic regularity
constructs all smooth representatives; their uniqueness is retained.
This includes dimension two and asserts no joint Green kernel.
New bridge: Codex AI; Mathlib Riesz/extension and
PDEAtlas local regularity are reused through the attributed imports. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} [NeZero n]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

 theorem exists_homogeneous_family_evaluation_source
    (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (E : X →L[ℝ] H¹(V))
    (hE : ∀ z : X, ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (E z) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0)
    (x : Space n) (hx : x ∈ V) :
    ∃ B : ℝ, 0 < B ∧ ∃ G : DerivLp n 2 V, ‖G‖ ≤ B ∧
      ∀ (z : X) (f : Space n → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f V →
        f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) →
        Integrable (fun y => G y * wkpBaseCoordinateCLM (E z) y)
          (SobolevSpace.domainMeasure n V) ∧
        (∫ y, G y * wkpBaseCoordinateCLM (E z) y
          ∂SobolevSpace.domainMeasure n V) = f x := by
  obtain ⟨e,he⟩ := exists_homogeneous_family_evaluation V hV p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi E hE x hx
  obtain ⟨B,hB,hpoint⟩ := exists_homogeneous_point_bound V hV p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi x hx
  let L : X →L[ℝ] DerivLp n 2 V := wkpBaseCoordinateCLM.comp E
  have hbound (z : X) : ‖e z‖ ≤ B * ‖L z‖ := by
    obtain ⟨f,hf,hrep⟩ := exists_smooth_representative_of_tested_tensor V hV
      p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
      0 (fun _ => 0) contDiffOn_const
      (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)) (E z) (by
        intro φ
        rw [hE z φ]
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with y hy
        simp only [hy,Pi.zero_apply,zero_mul])
    rw [he z f hf hrep]
    exact hpoint (E z) f hf hrep.symm (hE z)
  let G : DerivLp n 2 V := rieszReadoutSource L e.toLinearMap
  refine ⟨B,hB,G,rieszReadoutSource_norm_le L e.toLinearMap B hB.le hbound,?_⟩
  intro z f hf hrep
  have hpair : ⟪G,wkpBaseCoordinateCLM (E z)⟫_ℝ = f x :=
    (rieszReadoutSource_pair L e.toLinearMap B hbound z).trans (he z f hf hrep)
  have heq : (fun y => ⟪G y,wkpBaseCoordinateCLM (E z) y⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V]
        fun y => G y * wkpBaseCoordinateCLM (E z) y :=
    .of_forall fun y => by simp only [Real.inner_apply]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) G (wkpBaseCoordinateCLM (E z))).congr heq,?_⟩
  rw [L2.inner_def] at hpair
  exact (integral_congr_ae heq).symm.trans hpair

end WeightedCalderon.LinearizedLocal

end
