module
public import ActualLocalFiniteOrderGermExtension
public import ActualC2ScalarCompositionDerivativeHolder
/-! A genuine C2 scalar germ composed with an actual C1 parameter field has
ONE ambient C1 representative with the SAME derivative Holder exponent on any
given compact convex window. The finite C2 germ is extended by a real cutoff;
no fixed infinity neighborhood is inferred from infinity at one point.
The germ and actual derivative bounds are constructed, with attribution to the
project finite-germ/real-chain proofs and Mathlib cutoff calculus. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem exists_actual_C1_holder_scalar_germ_composition
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K) (x0 : E)
    (u : F → ℝ) (g : E → F) (hu : ContDiffAt ℝ 2 u (g x0))
    (hg : ContDiff ℝ 1 g) (Cg a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hDg : HolderOnWith Cg a (fderiv ℝ g) K) :
    ∃ (v : E → ℝ) (C : ℝ≥0),ContDiff ℝ 1 v ∧
      HolderOnWith C a (fderiv ℝ v) K ∧ v =ᶠ[𝓝 x0] u ∘ g := by
  obtain ⟨U,hU,hUc,hGerm⟩ :=
    exists_actual_compact_finite_order_extension_of_germ 2 u (g x0) hu
  obtain ⟨C,hC⟩ :=
    exists_actual_compact_C1_holder_derivative_of_C2_scalar_composition
      K hK hConv U hU g hg Cg a ha ha1 hDg
  refine ⟨U ∘ g,C,(hU.of_le (by norm_num)).comp hg,hC,?_⟩
  exact (hg.continuous.tendsto x0).eventually hGerm

end WeightedCalderon.CriticalRegularity
