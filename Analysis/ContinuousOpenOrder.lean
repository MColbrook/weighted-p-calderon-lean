module
public import ContinuousOpenRange

/-! Continuous variable order bounds hold pointwise on the actual open core
when proved almost everywhere. The positive excess and open-positive-volume
uniqueness are reused from Mathlib. This permits genuine trace error bounds
whose right side is the height, rather than a constant.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem actual_continuousOn_open_le_of_ae
    {n : ℕ} (O D : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O) (hOD : O ⊆ D)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hAE : ∀ᵐ x ∂volume.restrict D,x ∈ O → f x ≤ g x) :
    ∀ x ∈ O,f x ≤ g x := by
  let H := fun x => max (f x-g x) 0
  have hH : ContinuousOn H O := (hf.sub hg).sup continuousOn_const
  have hz : H =ᵐ[volume.restrict O] (fun _ => (0 : ℝ)) := by
    filter_upwards [hAE.filter_mono (ae_mono (Measure.restrict_mono hOD le_rfl)),
      ae_restrict_mem hO.measurableSet] with x hx hxO
    exact max_eq_right (sub_nonpos.mpr (hx hxO))
  have hEq := Measure.eqOn_open_of_ae_eq hz hO hH continuousOn_const
  intro x hx
  have hh : f x-g x ≤ 0 := (le_max_left _ _).trans_eq (hEq hx)
  linarith

end WeightedCalderon.CriticalRegularity
