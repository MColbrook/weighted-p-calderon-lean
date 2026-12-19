module
public import AnnularGreenDilation
public import AnnularGreenCross
public import Proof.CalderonN.DilatedGreenBounds
import all Proof.CalderonN.DilatedGreenBounds

/-! Actual dilated mixed seed, adapted from pinned BSD-3-Clause OpenAICalderon DilatedGreenBounds with AnnularGreenGerm and the PROVED mixed harmonic seed. All scalar/distance homogeneity definitions are the original ones. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter Metric
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}

theorem dilatedInitialGreen_productSolution [NeZero n] (hn : 2 ≤ n)
    {Ω W : Set (X n)} (hΩ : IsOpen Ω) (hW : IsOpen W) {g₁ g₂ : MetricField n}
    (hg₁ : SmoothMetric Ω g₁) (hg₂ : SmoothMetric Ω g₂)
    {G₁ G₂ : X n × X n → ℝ} (hG₁ : AnnularGreenGerm Ω g₁ G₁) (hG₂ : AnnularGreenGerm Ω g₂ G₂)
    (hmetric : EqOn g₁ g₂ W) (hgreen : EqOn G₁ G₂ (OffDiagonal W))
    {lam : ℝ} (hlam : 0 < lam) :
    ProductSolutionOn (dilatedMetric g₁ lam) (dilatedMetric g₂ lam)
      (knownCross {x | lam • x ∈ Ω} {x | lam • x ∈ W})
      (dilatedInitialGreen W G₁ G₂ lam) := by
  have hc : Continuous (fun x : X n => lam • x) := (lam • ContinuousLinearMap.id ℝ (X n)).continuous
  unfold dilatedInitialGreen
  apply annular_initialGreenKernel_productSolution (hΩ.preimage hc) (hW.preimage hc)
    (smoothMetric_dilated hg₁ lam) (smoothMetric_dilated hg₂ lam)
    (hG₁.dilated hn hΩ hg₁ hlam) (hG₂.dilated hn hΩ hg₂ hlam)
  · exact fun _ hx => hmetric hx
  · intro q hq
    refine congrArg (fun v : ℝ => lam ^ (n-2) * v)
      (hgreen (x := (lam • q.1, lam • q.2)) ⟨hq.1, hq.2.1, ?_⟩)
    intro h
    apply hq.2.2
    simpa only [inv_smul_smul₀ hlam.ne'] using congrArg (fun z : X n => lam⁻¹ • z) h


end WeightedCalderon.GreenSource
end
