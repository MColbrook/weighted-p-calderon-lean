module
public import AnnularGreenHarmonic
public import Proof.CalderonN.GreenCross

/-! Genuine mixed product-harmonic continuation seed from annular Green data. Adapted from pinned BSD-3-Clause OpenAICalderon GreenCross.initialGreenKernel_productSolution: same geometric/product proof, with AnnularGreenGerm and its PROVED off-pole equations. No column L1. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}

theorem annular_initialGreenKernel_productSolution [NeZero n]
    {Ω W : Set (X n)} (hΩ : IsOpen Ω) (hW : IsOpen W) {g₁ g₂ : (MetricField n)}
    (hg₁ : SmoothMetric Ω g₁) (hg₂ : SmoothMetric Ω g₂)
    {G₁ G₂ : (X n) × (X n) → ℝ} (hG₁ : AnnularGreenGerm Ω g₁ G₁) (hG₂ : AnnularGreenGerm Ω g₂ G₂)
    (hmetric : EqOn g₁ g₂ W) (hgreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ProductSolutionOn g₁ g₂ (knownCross Ω W) (initialGreenKernel W G₁ G₂) := by
  let U₁ := OffDiagonal Ω ∩ Prod.snd ⁻¹' W
  let U₂ := OffDiagonal Ω ∩ Prod.fst ⁻¹' W
  have hU₁ : IsOpen U₁ := (isOpen_offDiagonal hΩ).inter (hW.preimage continuous_snd)
  have hU₂ : IsOpen U₂ := (isOpen_offDiagonal hΩ).inter (hW.preimage continuous_fst)
  have h₁ : ProductSolutionOn g₁ g₂ U₁ G₁ := by
    refine ⟨hG₁.1.mono inter_subset_left, ?_, ?_⟩
    · intro q hq
      exact (hG₁.harmonic_left hΩ hg₁ hq.1.2.1).2 q.1 ⟨hq.1.1, hq.1.2.2⟩
    · intro q hq
      have he := laplace_congrOn hW hmetric (f := fun y => G₁ (q.1, y)) (fun _ _ => rfl) hq.2
      exact he.symm.trans
        ((hG₁.harmonic_right hΩ hg₁ hq.1.1).2 q.2 ⟨hq.1.2.1, Ne.symm hq.1.2.2⟩)
  have h₂ : ProductSolutionOn g₁ g₂ U₂ G₂ := by
    refine ⟨hG₂.1.mono inter_subset_left, ?_, ?_⟩
    · intro q hq
      have he := laplace_congrOn hW hmetric (f := fun x => G₂ (x, q.2)) (fun _ _ => rfl) hq.2
      exact he.trans
        ((hG₂.harmonic_left hΩ hg₂ hq.1.2.1).2 q.1 ⟨hq.1.1, hq.1.2.2⟩)
    · intro q hq
      exact (hG₂.harmonic_right hΩ hg₂ hq.1.1).2 q.2 ⟨hq.1.2.1, Ne.symm hq.1.2.2⟩
  have hF₁ := h₁.congr hU₁ (fun _ hp => initialGreenKernel_eq_left G₁ G₂ hp.2)
  have hF₂ := h₂.congr hU₂ (fun _ hp => initialGreenKernel_eq_right hgreen hp.2 hp.1.2.2)
  have hf (q : (X n) × (X n)) (hq : q ∈ knownCross Ω W) : q ∈ U₁ ∨ q ∈ U₂ :=
    hq.2.imp (fun h => ⟨hq.1, h⟩) (fun h => ⟨hq.1, h⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases hf q hq with hq₁ | hq₂
    · exact (hF₁.1.contDiffAt (hU₁.mem_nhds hq₁)).contDiffWithinAt
    · exact (hF₂.1.contDiffAt (hU₂.mem_nhds hq₂)).contDiffWithinAt
  · intro q hq
    exact (hf q hq).elim (hF₁.2.1 q) (hF₂.2.1 q)
  · intro q hq
    exact (hf q hq).elim (hF₁.2.2 q) (hF₂.2.2 q)


end WeightedCalderon.GreenSource
end
