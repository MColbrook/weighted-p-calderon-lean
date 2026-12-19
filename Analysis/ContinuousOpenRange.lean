module
public import ContinuousBallRange

/-! Extend the attributed Mathlib open-measure argument from balls to actual
open sets. This is used on the upper half-ball, never on the lower half where
the native AE hypothesis says nothing. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem continuousOn_open_norm_bound_of_ae
    {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (O D : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O) (hOD : O ⊆ D)
    (G : EuclideanSpace ℝ (Fin n) → F) (hG : ContinuousOn G O)
    (c : F) (δ : ℝ)
    (hbound : ∀ᵐ x ∂volume.restrict D, x ∈ O → ‖G x-c‖ ≤ δ) :
    ∀ x ∈ O, ‖G x-c‖ ≤ δ := by
  let H (x : EuclideanSpace ℝ (Fin n)) := max (‖G x-c‖-δ) 0
  have hT : ContinuousOn (fun x => ‖G x-c‖-δ) O :=
    ((hG.sub continuousOn_const).norm).sub continuousOn_const
  have hH : ContinuousOn H O := hT.sup continuousOn_const
  have hAE : H =ᵐ[volume.restrict O] (fun _ => (0 : ℝ)) := by
    filter_upwards [hbound.filter_mono (ae_mono (Measure.restrict_mono hOD le_rfl)),
      ae_restrict_mem hO.measurableSet] with x hx hxO
    exact max_eq_right (sub_nonpos.mpr (hx hxO))
  have heq := Measure.eqOn_open_of_ae_eq hAE hO hH continuousOn_const
  intro x hx
  have hh : ‖G x-c‖-δ ≤ 0 := (le_max_left _ _).trans_eq (heq hx)
  linarith

end WeightedCalderon.CriticalRegularity
