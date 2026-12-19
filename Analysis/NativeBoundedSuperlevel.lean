module

public import NativeSuperlevelMeasure
public import NativeSuperlevelLoad

/-!
# Actual bounded native states have genuine superlevel tail norm bounds

The literal native positive-part graph and actual a.e. upper bound of a
state give its true L2 tail norm bounded by the height gap times the
square root of the actual superlevel measure. The squared version is
proved too. This is native measure/graph algebra, not a supplied tail
estimate, and is used with the proved signed normalized gradient cap.
Author: Codex AI; reuse the actual positive-part
chain rule and proved restricted-load norm estimate.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem native_superlevel_tail_norm_of_upper_bound {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (H k : ℝ) (hk : k ≤ H)
    (hupper : ∀ᵐ x ∂domainMeasure n V, wkpBaseCoordinateCLM u x ≤ H) :
    let U := u-wkpConstant k
    let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part U
    ‖wkpBaseCoordinateCLM T‖ ≤ (H-k)*(domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x}^(1/2 : ℝ) ∧
    ‖wkpBaseCoordinateCLM T‖^2 ≤ (H-k)^2*(domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} := by
  let U := u-wkpConstant k
  let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part U
  let E := {x | 0 < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hshift : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => wkpBaseCoordinateCLM u x-k := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM (wkpConstant (n := n) (p := 2) (Ω := V) k)),
      wkpConstant_base_ae (n := n) (p := 2) (Ω := V) k] with x hx hc
    simpa only [Pi.sub_apply,hc] using hx
  have hTbase : (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => if 0 < wkpBaseCoordinateCLM U x then wkpBaseCoordinateCLM U x else 0 :=
    lipschitzCompositionOn_posPart_coordinate_ae U (baseIndex n 1)
  have hb : ∀ᵐ x ∂domainMeasure n V, ‖wkpBaseCoordinateCLM T x‖ ≤ H-k := by
    filter_upwards [hTbase,hshift,hupper] with x hx hs hu
    rw [hx]
    by_cases hp : 0 < wkpBaseCoordinateCLM U x
    · rw [ite_eq_left hp,Real.norm_eq_abs,abs_of_pos hp,hs]
      linarith
    · rw [ite_eq_right hp,norm_zero]
      linarith
  have hrep : (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => if 0 < wkpBaseCoordinateCLM U x then wkpBaseCoordinateCLM T x else 0 := by
    filter_upwards [hTbase] with x hx
    by_cases hp : 0 < wkpBaseCoordinateCLM U x
    · rw [ite_eq_left hp]
    · simpa only [ite_eq_right hp] using hx
  have hnorm := native_norm_superlevel_forcing_le U (wkpBaseCoordinateCLM T) (wkpBaseCoordinateCLM T)
    (sub_nonneg.mpr hk) hb hrep
  have hIndicator : (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      E.indicator (wkpBaseCoordinateCLM T) := by
    filter_upwards [hrep] with x hx
    by_cases hp : x ∈ E
    · exact (indicator_of_mem hp (wkpBaseCoordinateCLM T)).symm
    · have hp' : ¬0 < wkpBaseCoordinateCLM U x := hp
      simpa only [ite_eq_right hp',indicator_of_notMem hp] using hx
  have hsquare := L2_restricted_load_norm_sq_le (domainMeasure n V) (wkpBaseCoordinateCLM T) (wkpBaseCoordinateCLM T)
    E hE (H-k) (sub_nonneg.mpr hk) hb hIndicator
  have hset : E =ᵐ[domainMeasure n V] {x | k < wkpBaseCoordinateCLM u x} := by
    filter_upwards [hshift] with x hx
    change (0 < wkpBaseCoordinateCLM U x) = (k < wkpBaseCoordinateCLM u x)
    rw [hx]
    exact propext sub_pos
  have hreal : (domainMeasure n V).real E = (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} :=
    congrArg ENNReal.toReal (measure_congr hset)
  change ‖wkpBaseCoordinateCLM T‖ ≤ _ ∧ ‖wkpBaseCoordinateCLM T‖^2 ≤ _
  dsimp only [E] at hreal
  rw [hreal] at hnorm
  rw [show (domainMeasure n V).real E = (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} from hreal] at hsquare
  exact ⟨hnorm,hsquare⟩


end WeightedCalderon.CriticalRegularity
