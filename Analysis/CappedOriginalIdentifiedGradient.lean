module

public import GlobalCappedGradientCompactness
public import NativeWeakGradientIdentification
public import CappedOriginalWeakGraphLimit

/-!
# Actual original-data global scalar graph with its original Lp gradient identified

One actual source Dirichlet family is selected. Its constructed global a.e.
gradient subsequence and original p-energy limit are synchronized with a true
weak scalar min(p,2) graph limit from that same subsequence. Higher-Lq
uniform integrability, actual L1 convergence and dual separation identify
its literal native gradient with that a.e. limit. The actual original affine
q-trace and source capped equations are retained. The original-p scalar
trace upgrade, original PDE and C1/boundary regularity remain separate work.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_original_data_scalar_limit_with_identified_p_gradient {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop) :
    ∃ (E0 : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (φ : ℕ → ℕ)
      (Q W : WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n))),
      0 ≤ E0 ∧ StrictMono φ ∧
      (wkpBaseCoordinateCLM Q : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM Q : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      W - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := (cappedMinimumExponent p : ENNReal))
        (Ω := (D.carrier : Set (Space n))) ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E0) ∧
      MemLp (fun x => wkpGradientCLM W x) (ENNReal.ofReal p) (domainMeasure n D.carrier) ∧
      Integrable (fun x => ‖wkpGradientCLM W x‖ ^ p) (domainMeasure n D.carrier) ∧
      (∫ x, ‖wkpGradientCLM W x‖ ^ p ∂domainMeasure n D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x))) := by
  letI : IsFiniteMeasure (domainMeasure n (D.carrier : Set (Space n))) := ⟨by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨G, E0, hE0, hbase, hgrad, hfamily⟩ :=
    exists_original_data_uniform_capped_weak_Dirichlet_energy D hn p hp γ hγ f hf
  have hex j := hfamily (ε j) (hε j) (hε1 j) (L j) (hL j)
  choose U htrace hweak hsize henergy using hex
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0 := by
    obtain ⟨hi, hz⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T =ᵐ[domainMeasure n D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hz⟩
  obtain ⟨a, φ, hφ, ha, hmem, hi, hI, halim⟩ := exists_global_capped_gradient_ae_subsequence_with_original_energy
    (by omega : 0 < n) D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc ε L hε hε1 hL hεlim hLlim
    U hweakb E0 hE0 henergy
  let J : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)) →L[ℝ]
      WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n)) :=
    lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p)
  let Q := J G
  let V := fun j => J (U (φ j))
  obtain ⟨B, hB, hnorm⟩ := exists_uniform_capped_minimum_graph_budget
    (by omega : 0 < n) D.bounded p hp G E0 hE0
  have hVbound j : ‖V j‖ ≤ B :=
    hnorm (ε (φ j)) (hε (φ j)) (hε1 (φ j)) (L (φ j)) (hL (φ j)) (U (φ j)) (htrace (φ j)) (henergy (φ j))
  have hVtrace j : V j - Q ∈ wkp0SubmoduleOn (n := n) (k := 1)
      (p := (cappedMinimumExponent p : ENNReal)) (Ω := (D.carrier : Set (Space n))) := by
    have hh := lowerExponent_preserves_native_zeroTrace (cappedMinimumExponent_ennreal_le_two p)
      (⟨U (φ j) - G, htrace (φ j)⟩ : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)))
    simpa only [map_sub] using! hh
  have hq : (1 : ENNReal) < cappedMinimumExponent p := by exact_mod_cast cappedMinimumExponent_gt_one p hp
  obtain ⟨W, F, hF, hWtrace, hWweak⟩ := exists_native_affine_weak_ultrafilter_limit
    hq ENNReal.coe_ne_top Q V hVtrace B hVbound
  have hVgrad j : (wkpGradientCLM (V j) : Space n → Space n) =ᵐ[domainMeasure n D.carrier]
      fun x => wkpGradientCLM (U (φ j)) x :=
    lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) (U (φ j))
  have hValim : ∀ᵐ x ∂domainMeasure n D.carrier,
      Tendsto (fun j => wkpGradientCLM (V j) x) atTop (𝓝 (a x)) := by
    filter_upwards [ae_all_iff.mpr hVgrad, halim] with x hx hlx
    simpa only [hx] using! hlx
  have hWa := native_weak_gradient_eq_ae_limit hq ENNReal.coe_ne_top V W F hF hWweak B hB hVbound a hValim
  have hWmem := MemLp.ae_eq hWa.symm hmem
  have heqI : (fun x => ‖wkpGradientCLM W x‖ ^ p) =ᵐ[domainMeasure n D.carrier] fun x => ‖a x‖ ^ p := by
    filter_upwards [hWa] with x hx
    rw [hx]
  have hWlim : ∀ᵐ x ∂domainMeasure n D.carrier,
      Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x)) := by
    filter_upwards [hWa, halim] with x hx hlx
    simpa only [hx] using! hlx
  have hQbase := (lowerExponentOfFiniteMeasure_apply_ae (cappedMinimumExponent_ennreal_le_two p) G (baseIndex n 1)).trans hbase
  have hQgrad := (lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) G).trans hgrad
  exact ⟨E0, U, φ, Q, W, hE0, hφ, hQbase, hQgrad, hWtrace, hweak, henergy, hWmem,
    hi.congr heqI.symm, (integral_congr_ae heqI).trans_le hI, hWlim⟩


end WeightedCalderon.CriticalRegularity
