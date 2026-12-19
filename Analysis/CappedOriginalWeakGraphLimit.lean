module

public import NativeMinimumGraphBudget
public import NativeAffineWeakCompactness
public import CappedOriginalUniformEnergy

/-!
# Original-data actual global weak scalar graph and trace limit

For every real p>1 the source capped Dirichlet family is constructed and
viewed at the genuine exponent min(p,2)>1. The actual global graph budget
and reflexivity produce an actual weak scalar graph limit in its fixed
original affine zero-trace class. Every approximant coordinate agrees a.e.
with its original native H1 coordinate. No original limit PDE, Lp trace
upgrade for p>2, C1 or boundary-gradient assertion is made.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_original_data_capped_global_weak_graph_limit {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j) :
    ∃ (E B : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n)))
      (Q : WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n)))
      (V : ℕ → WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n)))
      (W : WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n)))
      (F : Ultrafilter ℕ),
      0 ≤ E ∧ 0 ≤ B ∧ (F : Filter ℕ) ≤ atTop ∧
      (wkpBaseCoordinateCLM Q : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM Q : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E) ∧
      (∀ j, (wkpBaseCoordinateCLM (V j) : Space n → ℝ) =ᵐ[domainMeasure n D.carrier]
        fun x => wkpBaseCoordinateCLM (U j) x) ∧
      (∀ j, (wkpGradientCLM (V j) : Space n → Space n) =ᵐ[domainMeasure n D.carrier]
        fun x => wkpGradientCLM (U j) x) ∧
      (∀ j, V j - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := (cappedMinimumExponent p : ENNReal))
        (Ω := (D.carrier : Set (Space n)))) ∧
      (∀ j, ‖V j‖ ≤ B) ∧
      W - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := (cappedMinimumExponent p : ENNReal))
        (Ω := (D.carrier : Set (Space n))) ∧
      (∀ ell : StrongDual ℝ (WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n))),
        Tendsto (fun j => ell (V j)) (F : Filter ℕ) (𝓝 (ell W))) := by
  letI : IsFiniteMeasure (domainMeasure n (D.carrier : Set (Space n))) := ⟨by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨G, E, hE, hbase, hgrad, hfamily⟩ :=
    exists_original_data_uniform_capped_weak_Dirichlet_energy D hn p hp γ hγ f hf
  have hex j := hfamily (ε j) (hε j) (hε1 j) (L j) (hL j)
  choose U htrace hweak hsize henergy using hex
  let J : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)) →L[ℝ]
      WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n)) :=
    lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p)
  let Q := J G
  let V := fun j => J (U j)
  obtain ⟨B, hB, hnorm⟩ := exists_uniform_capped_minimum_graph_budget
    (by omega : 0 < n) D.bounded p hp G E hE
  have hVbound j : ‖V j‖ ≤ B := hnorm (ε j) (hε j) (hε1 j) (L j) (hL j) (U j) (htrace j) (henergy j)
  have hVtrace j : V j - Q ∈ wkp0SubmoduleOn (n := n) (k := 1)
      (p := (cappedMinimumExponent p : ENNReal)) (Ω := (D.carrier : Set (Space n))) := by
    have hh := lowerExponent_preserves_native_zeroTrace (cappedMinimumExponent_ennreal_le_two p)
      (⟨U j - G, htrace j⟩ : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)))
    simpa only [map_sub] using! hh
  have hq : (1 : ENNReal) < cappedMinimumExponent p := by
    exact_mod_cast cappedMinimumExponent_gt_one p hp
  obtain ⟨W, F, hF, hWtrace, hWweak⟩ := exists_native_affine_weak_ultrafilter_limit
    hq ENNReal.coe_ne_top Q V hVtrace B hVbound
  have hQbase : (wkpBaseCoordinateCLM Q : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f :=
    (lowerExponentOfFiniteMeasure_apply_ae (cappedMinimumExponent_ennreal_le_two p) G (baseIndex n 1)).trans hbase
  have hQgrad : (wkpGradientCLM Q : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f :=
    (lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) G).trans hgrad
  have hVbase j : (wkpBaseCoordinateCLM (V j) : Space n → ℝ) =ᵐ[domainMeasure n D.carrier]
      fun x => wkpBaseCoordinateCLM (U j) x :=
    lowerExponentOfFiniteMeasure_apply_ae (cappedMinimumExponent_ennreal_le_two p) (U j) (baseIndex n 1)
  have hVgrad j : (wkpGradientCLM (V j) : Space n → Space n) =ᵐ[domainMeasure n D.carrier]
      fun x => wkpGradientCLM (U j) x :=
    lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) (U j)
  exact ⟨E, B, U, Q, V, W, F, hE, hB, hF, hQbase, hQgrad, hweak, henergy, hVbase, hVgrad, hVtrace, hVbound, hWtrace, hWweak⟩


end WeightedCalderon.CriticalRegularity
