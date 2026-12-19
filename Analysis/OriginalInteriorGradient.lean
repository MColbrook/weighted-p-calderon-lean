module

public import OriginalCappedApproximation
public import CappedCompactGradientBudget

/-!
# Actual interior essential gradient bounds for every original weak background

The genuine original weak Dirichlet solution is identified with the proved
capped-gradient limit. The regularization-independent weak-PDE Moser budget
passes through that actual a.e. limit on every compact interior set.
This proves local essential boundedness of the original weak gradient.
Gradient continuity, critical-set differentiability, and closure/boundary
bounds are not inferred from this essential bound.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem original_weak_gradient_bounded_on_compact {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (K : Set (Space n)) (hK : IsCompact K) (hKΩ : K ⊆ D.carrier) :
    ∃ N : ℝ, 0 < N ∧ ∀ᵐ x ∂domainMeasure n D.carrier, x ∈ K → ‖g x‖ ≤ N := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let L : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hε j : 0 < ε j := by dsimp [ε]; positivity
  have hε1 j : ε j ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hL j : 1 ≤ L j := by
    dsimp [L]
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLlim : Tendsto L atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (⌈a⌉₊)] with j hj
    have hja : a ≤ (j : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hj)
    dsimp [L]
    linarith
  obtain ⟨E0,U,φ,hE0,_,hweak,henergy,_,_,hlim⟩ :=
    original_weak_gradient_has_capped_approximating_family D hn p hp γ hγ f hf u g hu ht
      ε L hε hε1 hL hεlim hLlim
  obtain ⟨b,O,_,_,_,hb,hbc,hKO,hmatch,_,_,_,_⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0 := by
    obtain ⟨hi,hz⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T =ᵐ[domainMeasure n D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans hz⟩
  obtain ⟨N,hN,hbudget⟩ := exists_uniform_capped_gradient_budget_on_compact (by omega : 0 < n)
    D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc E0 hE0 K hK hKΩ
  have hbnd := hbudget ε L hε hε1 hL U hweakb henergy
  refine ⟨N,hN,?_⟩
  filter_upwards [hlim,ae_all_iff.mpr hbnd] with x hx hbndx hxK
  exact le_of_tendsto hx.norm (Eventually.of_forall fun j => hbndx (φ j) hxK)


end WeightedCalderon.CriticalRegularity
