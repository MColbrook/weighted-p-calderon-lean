module
public import FiniteOrderClosedHalfspaceHolderExtension
public import FiniteOrderCompactJetBounds
public import Mathlib.Topology.Algebra.Support

/-! Literal finite SCALAR reflection preserves actual compact support.
Only finitely many genuine invertible normal-dilation homeomorphisms sample
the original scalar. The resulting actual Ck,alpha scalar also has real
globally bounded jets through order k, derived from compact Ck regularity.
Codex AI; attributed Mathlib cocompact support,
PDEAtlas normal-dilation equivalences and actual scalar reflection reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_hasCompactSupport_finite_weighted_scalar_reflection
    {n : ℕ} (i : Fin n) (K : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (weightedReflectionFun i K f) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hEach (j : Fin (K+1)) :
      HasCompactSupport (fun x : E => f (normalDilation i (reflectionNode K j) x)) := by
    let e := normalDilationEquiv i (reflectionNode K j) (reflectionNode_neg K j).ne
    change HasCompactSupport (f ∘ e.toHomeomorph)
    exact hf.comp_homeomorph e.toHomeomorph
  have hAll : ∀ᶠ x in coclosedCompact E,∀ j : Fin (K+1),
      f (normalDilation i (reflectionNode K j) x)=0 :=
    Filter.eventually_all.mpr (fun j =>
      (hasCompactSupport_iff_eventuallyEq.mp (hEach j)).mono (fun x hx => by
        change f (normalDilation i (reflectionNode K j) x)=(0 : E → ℝ) x at hx
        simpa only [Pi.zero_apply] using hx))
  rw [hasCompactSupport_iff_eventuallyEq] at hf ⊢
  filter_upwards [hf,hAll] with x hx hxs
  change weightedReflectionFun i K f x=0
  by_cases h : x i<0
  · simp only [weightedReflectionFun,if_pos h,reflectedJet,hxs,mul_zero,Finset.sum_const_zero]
  · simp only [weightedReflectionFun,if_neg h]
    change f x=(0 : E → ℝ) x at hx
    simpa only [Pi.zero_apply] using hx

theorem exists_uniform_actual_compact_finite_order_halfspace_holder_scalar_extension
    {n : ℕ} (i : Fin n) (k : ℕ) (C a : ℝ≥0) :
    ∃ Cext : ℝ≥0,∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ k f {x | 0 ≤ x i} → HasCompactSupport f →
      HolderOnWith C a (iteratedFDerivWithin ℝ k f {x | 0 ≤ x i}) {x | 0 ≤ x i} →
      ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        ContDiff ℝ k g ∧ HasCompactSupport g ∧
        g=weightedReflectionFun i k f ∧ EqOn g f {x | 0 ≤ x i} ∧
        HolderWith Cext a (iteratedFDeriv ℝ k g) ∧ 0 ≤ M ∧
        (∀ j ≤ k,∀ x,‖iteratedFDeriv ℝ j g x‖ ≤ M) ∧
        ∀ j ≤ k,∀ x∈{x | 0 ≤ x i},
          iteratedFDeriv ℝ j g x=iteratedFDerivWithin ℝ j f {y | 0 ≤ y i} x := by
  obtain ⟨Cext,hExt⟩ :=
    exists_uniform_actual_finite_order_closed_halfspace_holder_scalar_extension i k C a
  refine ⟨Cext,?_⟩
  intro f hf hfc hHolder
  obtain ⟨g,hg,hLiteral,hEq,hH,hJets⟩ := hExt f hf hHolder
  have hgc : HasCompactSupport g := by
    rw [hLiteral]
    exact actual_hasCompactSupport_finite_weighted_scalar_reflection i k f hfc
  obtain ⟨M,hM,hBound⟩ := exists_actual_finite_order_compact_jet_bound k g hg hgc
  exact ⟨g,M,hg,hgc,hLiteral,hEq,hH,hM,hBound,hJets⟩

end WeightedCalderon.CriticalRegularity
