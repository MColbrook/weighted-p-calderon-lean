module

public import PDE.Analysis.MeasureTheory.DominatedLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Tactic

/-!
# Actual strong L2 convergence of uniformly bounded a.e.-convergent fields

Finite measure and the true uniform pointwise cap supply the dominating
L2 function. The limiting class and its representative identity are
constructed. Reuses PDEAtlas Team's proved dominated-Lp theorem at pinned
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0, and Mathlib.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_strong_L2_limit_of_bounded_ae_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ]
    (c : ℕ → Lp E 2 μ) (a : α → E) (ha : AEStronglyMeasurable a μ)
    (N : ℝ) (hN : 0 ≤ N)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖c j x‖ ≤ N)
    (halim : ∀ᵐ x ∂μ, Tendsto (fun j => c j x) atTop (𝓝 (a x))) :
    ∃ G : Lp E 2 μ, (G : α → E) =ᵐ[μ] a ∧ Tendsto c atTop (𝓝 G) := by
  have habound : ∀ᵐ x ∂μ, ‖a x‖ ≤ N := by
    filter_upwards [halim, ae_all_iff.mpr hbound] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  have hconst : MemLp (fun _ : α => N) (2 : ENNReal) μ := memLp_const N
  have hamem : MemLp a (2 : ENNReal) μ := hconst.mono ha (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hN] using habound)
  have heLp := tendsto_Lp_of_tendsto_ae_of_ae_norm_le
    (p := (2 : ENNReal)) (by norm_num) (by norm_num)
    (fun j => (Lp.memLp (c j)).aestronglyMeasurable) hamem hconst
    (fun j => by simpa only [Real.norm_eq_abs, abs_of_nonneg hN] using hbound j) halim
  refine ⟨hamem.toLp a, hamem.coeFn_toLp, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm c a hamem).2 heLp


end WeightedCalderon.CriticalRegularity
