module
public import GlobalBoundedOriginalPGraph
public import NativeOriginalWeakSolution
public import CanonicalCappedParameters

/-! True uniform GLOBAL bound for EVERY original weak Dirichlet gradient.
Only original smooth bounded domain, real p>1, original smooth positive
weight near closure and smooth datum precede N>0. The actual globally
bounded capped family, strict AE gradient subsequence, native weak scalar
limit/gradient identification, original-p scalar and zero trace, literal
original compact-test PDE and full weak equation are all constructed.
Actual original Dirichlet uniqueness transports the bound to ANY given
original weak solution. No convergence, gradient bound, H2/trace/limit-PDE
or regularity certificate is supplied. This is an AE bound, not original
closure continuity or an ambient boundary Frechet derivative assertion.
Reuse with attribution Analytic AI's genuine limit/compact-test/uniqueness
assemblies and earlier native Sobolev/trace foundations; new source-only
bound-preserving composition Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_actual_original_global_weak_gradient_bound {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ N : ℝ,0 < N ∧ ∀ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g → SameTrace D.carrier p u f g (gradient f) →
        ∀ᵐ x ∂volume.restrict (D.carrier : Set (Space n)),‖g x‖ ≤ N := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨E0,N,U,φ,P,V,hE0,hN,hφ,hPbase,hPgrad,hV0,hweak,henergy,hi,hI,hlim,hVcap,hcompact⟩ :=
    exists_actual_bounded_capped_limit_original_p_graph D hn p hp γ hγ f hf
      canonicalCappedEpsilon canonicalCappedUpper canonicalCappedEpsilon_pos
        canonicalCappedEpsilon_le_one canonicalCappedUpper_ge_one
          canonicalCappedEpsilon_tendsto_zero canonicalCappedUpper_tendsto_infty
  obtain ⟨hsolution,htrace⟩ := original_weak_solution_of_native_compact_tests D hn p hp γ hγ f P V
    hPbase hPgrad hV0 (fun ψ => (hcompact ψ).2)
  have hfmem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space n)) (subset_univ _) f hf.contDiffOn
  refine ⟨N,hN,?_⟩
  intro u g hu ht
  have hga := (weakDirichlet_unique_of_smoothWeight D hn hγ hsolution hu
    (sameTrace_of_same_extension hp hsolution.2.1 hu.2.1 hfmem htrace ht)).2
  filter_upwards [hVcap,hga] with x hx heq
  change ‖g x‖ ≤ N
  rw [← heq]
  exact hx

end WeightedCalderon.Extension
