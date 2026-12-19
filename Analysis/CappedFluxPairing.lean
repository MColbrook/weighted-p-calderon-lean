module

public import CappedFluxL2

/-! Actual integrable L2 pairings for the constructed capped flux.
Author: Codex AI. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}

set_option backward.isDefEq.respectTransparency false

theorem cappedFluxLp_integrable_pair (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (G T : Lp E 2 μ) :
    Integrable (fun x => ⟪cappedRegularizedFlux p 1 ε L (G x), T x⟫_ℝ) μ ∧
      (∫ x, ⟪cappedRegularizedFlux p 1 ε L (G x), T x⟫_ℝ ∂μ) =
        ⟪cappedFluxLp p ε L hp hε hL G, T⟫_ℝ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (cappedFluxLp p ε L hp hε hL G) T
  have heq : (fun x => ⟪cappedRegularizedFlux p 1 ε L (G x), T x⟫_ℝ) =ᵐ[μ]
      fun x => ⟪cappedFluxLp p ε L hp hε hL G x, T x⟫_ℝ := by
    filter_upwards [cappedFluxLp_ae p ε L hp hε hL G] with x hx
    rw [hx]
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans (L2.inner_def _ _).symm⟩

theorem real_L2_mul_integral (f g : Lp ℝ 2 μ) :
    Integrable (fun x => f x * g x) μ ∧ (∫ x, f x * g x ∂μ) = ⟪f, g⟫_ℝ := by
  constructor
  · simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using L2.integrable_inner (𝕜 := ℝ) f g
  · rw [L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial, mul_comm])


end WeightedCalderon.CriticalRegularity
