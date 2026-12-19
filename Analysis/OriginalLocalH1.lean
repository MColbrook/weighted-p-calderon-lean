module

public import OriginalInteriorGradient
public import NativeGradientPotentialIdentification

/-!
# Every actual original weak Dirichlet state has its true local H1 graph

For arbitrary original p>1, a compact-interior Moser cap and the actual
capped-gradient sequence construct a genuine native H1 scalar graph on
any interior ball. The scalar is identified with the original weak value
by actual weak-gradient constancy, retaining its additive normalization.
No H1 premise for the original p<2 state, scalar equality certificate,
classical differentiability or gradient continuity is assumed.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

theorem original_weak_solution_has_local_H1_graph {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (z : Space n) (r : ℝ) (hr : 0 < r) (hKΩ : closedBall z r ⊆ D.carrier) :
    ∃ W : WkpSpaceOn n 1 2 (ball z r),
      (wkpBaseCoordinateCLM W : Space n → ℝ) =ᵐ[domainMeasure n (ball z r)] u ∧
      (wkpGradientCLM W : Space n → Space n) =ᵐ[domainMeasure n (ball z r)] g := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  letI : IsFiniteMeasure (domainMeasure n (ball z r)) := ⟨by
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_apply_univ] using
      isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩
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
    D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc E0 hE0
      (closedBall z r) (isCompact_closedBall _ _) hKΩ
  have hBΩ : ball z r ⊆ D.carrier := ball_subset_closedBall.trans hKΩ
  have hμ : domainMeasure n (ball z r) ≤ domainMeasure n D.carrier := domainMeasure_le hBΩ
  have hbnd j : ∀ᵐ x ∂domainMeasure n (ball z r), ‖wkpGradientCLM (U (φ j)) x‖ ≤ N := by
    filter_upwards [(hbudget ε L hε hε1 hL U hweakb henergy (φ j)).filter_mono (ae_mono hμ),
      ae_restrict_mem measurableSet_ball] with x hx hxb
    exact hx (ball_subset_closedBall hxb)
  let Vp := hu.2.1.toAtlasSobolev
  let Vb := restrictCLM measurableSet_ball hBΩ Vp
  have hqp : (cappedMinimumExponent p : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal,cappedMinimumExponent_coe p hp]
    exact ENNReal.ofReal_le_ofReal (min_le_left p 2)
  let G := lowerExponentOfFiniteMeasureCLM hqp Vb
  have hGgrad : (wkpGradientCLM G : Space n → Space n) =ᵐ[domainMeasure n (ball z r)] g :=
    (lowerExponent_gradient_ae hqp Vb).trans
      ((wkpGradientCLM_restrictCLM_ae measurableSet_ball hBΩ Vp).trans
        (hu.2.1.toAtlasSobolev_gradient_ae.filter_mono (ae_mono hμ)))
  have hGbase : (wkpBaseCoordinateCLM G : Space n → ℝ) =ᵐ[domainMeasure n (ball z r)] u :=
    (lowerExponentOfFiniteMeasure_apply_ae hqp Vb (baseIndex n 1)).trans
      ((restrictCLM_apply_ae measurableSet_ball hBΩ Vp (baseIndex n 1)).trans
        (hu.2.1.toAtlasSobolev_value_ae.filter_mono (ae_mono hμ)))
  obtain ⟨W,hWbase,hWgrad⟩ := exists_identified_H1_graph_of_bounded_ae_gradient_limit
    (by omega : 0 < n) z r hr hBΩ (cappedMinimumExponent_ennreal_le_two p) G (fun j => U (φ j)) g
    (hu.2.1.gradient_memLp.aestronglyMeasurable.mono_measure hμ) hGgrad N hN.le hbnd
    (hlim.filter_mono (ae_mono hμ))
  exact ⟨W,hWbase.trans hGbase,hWgrad⟩


end WeightedCalderon.CriticalRegularity
