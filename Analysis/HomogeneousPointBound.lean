module

public import LinearizedHigherOrder
public import LocalSobolevPointBound
public import SourceExtension

/-! Point evaluation of a homogeneous solution of the actual linearized
tensor is bounded by the original local L2 value norm. Both the higher
Sobolev estimate and the cutoff point estimate are proved, and their
constants are selected before every state/representative. This is the
analytic input for a genuine local Riesz evaluation in the Green chain.
No point-evaluation estimate is assumed. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

variable {n : ℕ} [NeZero n]

 theorem exists_homogeneous_point_bound
    (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (x : Space n) (hx : x ∈ V) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : H¹(V)) (f : Space n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f V →
      (wkpBaseCoordinateCLM u : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f →
      (∀ φ : TestFunctionOn n V,
        (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM u y),
          gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0) →
      ‖f x‖ ≤ B * ‖wkpBaseCoordinateCLM u‖ := by
  obtain ⟨W,hW,hxW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hV (singleton_subset_iff.mpr hx)
  obtain ⟨χ,O,hχ,hχc,hχW,hO,hxO,hOW,hχone,_⟩ :=
    Extension.exists_cutoff_one_near_compact ({x} : Set (Space n)) W
      isCompact_singleton hW hxW
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space n)),ℝ) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  have hm : (n : ℝ) < 2*((n+2 : ℕ) : ℝ) := by
    exact_mod_cast (show n < 2*(n+2) by omega)
  obtain ⟨B,hB,hpoint⟩ := exists_cutoff_point_bound hm W hW ψ hχW
  obtain ⟨K,hK,hhigher⟩ := exists_homogeneous_interior_higherOrder_bound n V hV
    p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi W hW hWc hWV
  refine ⟨B*K+1,by positivity,?_⟩
  intro u f hf huf htest
  obtain ⟨U,hUbase,hUnorm⟩ := hhigher u htest
  have hsub : W ⊆ V := subset_closure.trans hWV
  have hUrep : (wkpBaseCoordinateCLM U : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n W] f := by
    rw [hUbase]
    exact (restrictDerivLp_apply_ae hsub (wkpBaseCoordinateCLM u)).trans
      (ae_mono (domainMeasure_le hsub) huf)
  have hψx : ψ x = 1 := hχone (hxO (mem_singleton x))
  calc
    ‖f x‖ ≤ B * ‖U‖ := hpoint U f (hf.mono hsub) hUrep x hψx
    _ ≤ B * (K * ‖wkpBaseCoordinateCLM u‖) := mul_le_mul_of_nonneg_left hUnorm hB
    _ ≤ (B*K+1) * ‖wkpBaseCoordinateCLM u‖ := by
      nlinarith [norm_nonneg (wkpBaseCoordinateCLM u)]

end WeightedCalderon.LinearizedLocal

end
