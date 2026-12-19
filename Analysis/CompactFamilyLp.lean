module

public import CompactFamilySmooth
public import PDE.Analysis.Calculus.CompactLpCurry

/-! A genuinely jointly smooth family with a common compact spatial
support is C-infinity in the actual Lp norm. The Lp classes are
identified only by their true AE representatives; no Lp-smoothness or
derivative certificate is supplied. The proof composes the constructed
sup-norm smooth family with the actual bounded zero-extension map.
Reuse: pinned PDEAtlas compact curry and continuous Lp zero extension
(Apache-2.0), Mathlib; new all-orders bridge by
Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.Parametric

open Set Filter MeasureTheory TopologicalSpace BoundedContinuousFunction
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

variable {E F G : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure F}

theorem contDiff_Lp_of_common_compact_support
    (K : Compacts F) [IsFiniteMeasure (μ.restrict (K : Set F))]
    (H : E × F → G) (hH : ContDiff ℝ ∞ H)
    (hK : ∀ x y, y ∉ (K : Set F) → H (x,y) = 0)
    (u : E → Lp G p μ)
    (hu : ∀ x, (u x : F → G) =ᵐ[μ] fun y => H (x,y)) :
    ContDiff ℝ ∞ u := by
  let T : (K →ᵇ G) →L[ℝ] Lp G p μ :=
    BoundedContinuousFunction.subtypeToLp K.isCompact.isClosed.measurableSet
  have hT (v : K →ᵇ G) :
      (T v : F → G) =ᵐ[μ]
        Function.extend Subtype.val v (fun _ : F => (0 : G)) :=
    BoundedContinuousFunction.coeFn_subtypeToLp
      (p := p) (μ := μ) K.isCompact.isClosed.measurableSet v
  have heq : (fun x => T (smoothCompactCurry H hH K x)) = u := by
    funext x
    apply Lp.ext
    filter_upwards [hT (smoothCompactCurry H hH K x), hu x] with y hyT hyu
    rw [hyT,hyu]
    by_cases hy : y ∈ (K : Set F)
    · exact Subtype.coe_injective.extend_apply _ _ (⟨y,hy⟩ : K)
    · rw [Function.extend_apply' _ _ y (by
        rintro ⟨z,rfl⟩
        exact hy z.property),hK x y hy]
  have hs := T.contDiff.comp (smoothCompactCurry_contDiff H hH K)
  simpa only [Function.comp_def,heq] using hs

theorem contDiff_linear_image_of_common_compact_support
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Compacts F) [IsFiniteMeasure (μ.restrict (K : Set F))]
    (H : E × F → G) (hH : ContDiff ℝ ∞ H)
    (hK : ∀ x y, y ∉ (K : Set F) → H (x,y) = 0)
    (u : E → Lp G p μ)
    (hu : ∀ x, (u x : F → G) =ᵐ[μ] fun y => H (x,y))
    (S : Lp G p μ →L[ℝ] Z) :
    ContDiff ℝ ∞ (fun x => S (u x)) :=
  S.contDiff.comp (contDiff_Lp_of_common_compact_support K H hH hK u hu)

end WeightedCalderon.Parametric
end
