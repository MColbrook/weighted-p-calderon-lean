module

public import HalfspaceRelativeNormalEnergy
public import FiniteSetL2Load

/-! True local upper-tail moment for an arbitrary native H1 normal state.
Only the actual upper bound on the displayed finite-measure window is
used. Genuine L2 integrability and the literal positive-part weak graph
give the moment bounded by height squared times the TRUE superlevel
measure. No trace, ambient finite measure or continuity is assumed.
Reuse attributed actual halfspace tail and Mathlib indicator integration.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_H1_upper_tail_local_moment {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (H k : ℝ) (hk : 0 ≤ k) (hkH : k ≤ H)
    (hupper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → wkpBaseCoordinateCLM U x ≤ H) :
    (∫ x in E,‖wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) x‖^2
      ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))≤
        (H-k)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let T := halfspaceUpperTailState k hk U
  let S := E ∩ {x | k < wkpBaseCoordinateCLM U x}
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable (wkpBaseCoordinateCLM U)).measurable)
  have hμS : μ S ≠ ∞ := ne_top_of_le_ne_top hμE (measure_mono inter_subset_left)
  have hTi : Integrable (fun x => ‖wkpBaseCoordinateCLM T x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp (wkpBaseCoordinateCLM T)).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ∞)
  have hleft := hTi.indicator hE
  have hright : Integrable (S.indicator (fun _ : EuclideanSpace ℝ (Fin (m+1)) => (H-k)^2)) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hμS)
  have hle : E.indicator (fun x => ‖wkpBaseCoordinateCLM T x‖^2) ≤ᵐ[μ]
      S.indicator (fun _ : EuclideanSpace ℝ (Fin (m+1)) => (H-k)^2) := by
    filter_upwards [hupper,halfspaceUpperTailState_base_ae k hk U] with x hu ht
    change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM U x-k) 0 at ht
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      by_cases ha : k < wkpBaseCoordinateCLM U x
      · rw [indicator_of_mem (show x ∈ S from ⟨hx,ha⟩),ht,
          max_eq_left (sub_nonneg.mpr ha.le),Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha.le)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_right (hu hx) k) 2
      · have hz : wkpBaseCoordinateCLM U x-k ≤ 0 := sub_nonpos.mpr (le_of_not_gt ha)
        simp only [indicator_of_notMem (show x ∉ S from fun h => ha h.2),ht,
          max_eq_right hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0),le_refl]
    · simp only [indicator_of_notMem hx,indicator_of_notMem (show x ∉ S from fun h => hx h.1),le_refl]
  have hi := integral_mono_ae hleft hright hle
  rw [integral_indicator hE,integral_indicator hS,setIntegral_const,smul_eq_mul] at hi
  exact hi.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
