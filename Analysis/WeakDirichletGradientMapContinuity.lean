module

public import WeakDirichletUniformCoefficientConvergence
public import WeakDirichletWellposed

/-!
# Continuity of the actual weak-gradient map from coefficient continuity

The true equations, same fixed quotient datum, coefficient-error controller
and genuine closure equicontinuity imply continuity into the ACTUAL compact
continuous-function space. No coefficient-to-solution continuity map is given.
The source uniform boundary equicontinuity estimate remains explicit.

Author: Codex AI. Reuse: actual coefficient variational/closure-measure
proofs, the genuine same-datum trace lemma, and Mathlib's compact-open/uniform
convergence equivalence, retaining their previous attribution.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem actual_weakDirichlet_gradient_map_continuousAt
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : X → Space n → ℝ) (x₀ : X)
    (hγ₀ : SmoothPositiveWeight D.carrier (γ x₀))
    (f : Space n → ℝ) (hfm : MemW1p D.carrier p f (gradient f))
    (U : X → Space n → ℝ) (G : X → Space n → Space n)
    (hγm : ∀ x, AEStronglyMeasurable (γ x) (domainMeasure D.carrier))
    (hU : ∀ x, IsWeakSolution D.carrier p (γ x) (U x) (G x))
    (htrace : ∀ x, SameTrace D.carrier p (U x) f (G x) (gradient f))
    (δ : X → ℝ) (hδ : ∀ x, 0 ≤ δ x)
    (hδcont : ContinuousAt δ x₀) (hδzero : δ x₀ = 0)
    (hclose : ∀ x, ∀ᵐ y ∂domainMeasure D.carrier, |γ x y - γ x₀ y| ≤ δ x)
    (heq : Equicontinuous
      (fun x (y : closure (D.carrier : Set (Space n))) => G x y)) :
    ContinuousAt
      (fun x => (⟨fun y : closure (D.carrier : Set (Space n)) => G x y,
        heq.continuous x⟩ :
          C(closure (D.carrier : Set (Space n)), Space n))) x₀ := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  letI : CompactSpace (closure (D.carrier : Set (Space n))) :=
    isCompact_iff_compactSpace.mp D.bounded.isCompact_closure
  have hg₀ : ContinuousOn (G x₀) (closure (D.carrier : Set (Space n))) :=
    continuousOn_iff_continuous_restrict.mpr (heq.continuous x₀)
  have hs : ∀ x, SameTrace D.carrier p (U x) (U x₀) (G x) (G x₀) :=
    fun x => sameTrace_of_same_extension hp (hU x).2.1 (hU x₀).2.1
      hfm (htrace x) (htrace x₀)
  have hδ₀ : Tendsto δ (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    simpa only [hδzero] using hδcont.tendsto
  have hc := actual_weakDirichlet_gradients_tendstoUniformlyOn_of_equicontinuous
    D hn hγ₀ (hU x₀) hg₀ γ U G δ (𝓝 x₀)
      hγm hU hs hδ hδ₀ hclose heq
  have hu : TendstoUniformly
      (fun x (y : closure (D.carrier : Set (Space n))) => G x y)
      (fun y : closure (D.carrier : Set (Space n)) => G x₀ y) (𝓝 x₀) :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hc
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr hu

end WeightedCalderon.WeakProblem
