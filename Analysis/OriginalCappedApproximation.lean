module

public import CappedOriginalSolution

/-!
# Every actual original weak Dirichlet gradient is a genuine capped-gradient limit

This applies the proved unique-original-solution identification to an arbitrary
actual weak background with the prescribed smooth source datum. The capped
source family and one strict global a.e. gradient subsequence are constructed;
no convergence, p membership or trace certificate is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem original_weak_gradient_has_capped_approximating_family {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop) :
    ∃ (E0 : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (φ : ℕ → ℕ),
      0 ≤ E0 ∧ StrictMono φ ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E0) ∧
      Integrable (fun x => ‖g x‖ ^ p) (domainMeasure n D.carrier) ∧
      (∫ x, ‖g x‖ ^ p ∂domainMeasure n D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (g x))) := by
  obtain ⟨E0,U,φ,v,a,hE0,hφ,hv,hvt,hweak,henergy,hi,hI,hlim,hunique⟩ :=
    exists_original_weak_solution_as_capped_gradient_limit D hn p hp γ hγ f hf
      ε L hε hε1 hL hεlim hLlim
  have hga := (hunique u g hu ht).2
  have hnorm : (fun x => ‖a x‖ ^ p) =ᵐ[domainMeasure n D.carrier] (fun x => ‖g x‖ ^ p) := by
    filter_upwards [hga] with x hx
    rw [hx]
  refine ⟨E0,U,φ,hE0,hφ,hweak,henergy,hi.congr hnorm,
    (integral_congr_ae hnorm).symm.trans_le hI,?_⟩
  filter_upwards [hlim,hga] with x hx heq
  simpa only [heq] using hx


end WeightedCalderon.CriticalRegularity
