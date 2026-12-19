module

public import CappedOriginalPGraph
public import NativeOriginalWeakSolution

/-!
# The actual capped source sequence converges to the unique original weak solution

This constructs the original W1p value/gradient pair and its actual affine
W0,1,p trace. Its original weighted PDE holds for every genuine zero-trace
Sobolev test. Strict monotonicity and the actual zero-trace uniqueness
identify it with every original weak solution for the source datum.
One strict subsequence of the constructed capped source family has the
actual original weak gradient as its a.e. limit on the complete domain.
No critical-background C1 or boundary-gradient conclusion is asserted.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_original_weak_solution_as_capped_gradient_limit {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop) :
    ∃ (E0 : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (φ : ℕ → ℕ)
      (u : Space n → ℝ) (g : Space n → Space n),
      0 ≤ E0 ∧ StrictMono φ ∧ IsWeakSolution D.carrier p γ u g ∧
      SameTrace D.carrier p u f g (gradient f) ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E0) ∧
      Integrable (fun x => ‖g x‖ ^ p) (domainMeasure n D.carrier) ∧
      (∫ x, ‖g x‖ ^ p ∂domainMeasure n D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (g x))) ∧
      ∀ (v : Space n → ℝ) (a : Space n → Space n),
        IsWeakSolution D.carrier p γ v a → SameTrace D.carrier p v f a (gradient f) →
        u =ᵐ[domainMeasure n D.carrier] v ∧ g =ᵐ[domainMeasure n D.carrier] a := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨E0,U,φ,P,V,hE0,hφ,hPbase,hPgrad,hV0,hweak,henergy,hi,hI,hlim,hcompact⟩ :=
    exists_original_data_capped_limit_in_original_p_graph D hn p hp γ hγ f hf ε L hε hε1 hL hεlim hLlim
  obtain ⟨hsolution,htrace⟩ := original_weak_solution_of_native_compact_tests D hn p hp γ hγ f P V
    hPbase hPgrad hV0 (fun ψ => (hcompact ψ).2)
  have hfmem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space n)) (subset_univ _) f hf.contDiffOn
  refine ⟨E0,U,φ,atlasValue V,atlasGradient V,hE0,hφ,hsolution,htrace,hweak,henergy,hi,hI,hlim,?_⟩
  intro v a hv ht
  exact weakDirichlet_unique_of_smoothWeight D hn hγ hsolution hv
    (sameTrace_of_same_extension hp hsolution.2.1 hv.2.1 hfmem htrace ht)


end WeightedCalderon.CriticalRegularity
