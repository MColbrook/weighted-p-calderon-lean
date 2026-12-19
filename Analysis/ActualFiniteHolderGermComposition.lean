module
public import ActualLocalFiniteOrderGermExtension
public import FiniteOrderActualHolderComposition

/-! Every genuine finite-order outer germ gives an actual global Ck
representative after composition, with the same top-jet Holder exponent.
The actual finite C(k+1) outer germ is extended by a true compact cutoff;
infinity at one point is never treated as infinity on a fixed room.
Reuses the independently AI-reviewed finite composition calculus and
Mathlib finite local smoothness/cutoffs. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_finite_holder_germ_composition
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K) (x0 : E)
    (u : F → G) (g : E → F) (hu : ContDiffAt ℝ (k+1) u (g x0))
    (hg : ContDiff ℝ k g) (Cg a : ℝ≥0) (ha : a ≤ 1)
    (hDg : HolderOnWith Cg a (iteratedFDeriv ℝ k g) K) :
    ∃ (v : E → G) (C : ℝ≥0),ContDiff ℝ k v ∧
      HolderOnWith C a (iteratedFDeriv ℝ k v) K ∧
      v =ᶠ[𝓝 x0] u ∘ g := by
  obtain ⟨U,hU,_,hGerm⟩ :=
    exists_actual_compact_finite_order_extension_of_germ (k+1) u (g x0) hu
  obtain ⟨C,hC⟩ :=
    exists_actual_finite_order_comp_top_jet_holder
      k K hK hConv g U hg hU Cg a ha hDg
  refine ⟨U ∘ g,C,(hU.of_le (by simp)).comp hg,hC,?_⟩
  exact (hg.continuous.tendsto x0).eventually hGerm

end WeightedCalderon.CriticalRegularity
