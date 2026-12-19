module
public import RieszOneUniformMass
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! Pointwise bounds for continuous readings of rough potentials.
Only the continuous difference is used; the correction itself need not
be continuous. Ordinary full support of Lebesgue measure upgrades a true
almost-everywhere inequality on an OPEN set. Mathlib Apache-2.0;
new assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem norm_le_on_open_of_ae
    {O : Set E} (hO : IsOpen O) (w b : E → ℝ)
    (hw : ContinuousOn w O) (hb : ContinuousOn b O)
    (hae : ∀ᵐ x ∂volume.restrict O,‖w x‖≤b x) :
    ∀ x∈O,‖w x‖≤b x := by
  let f : E → ℝ := fun x => max (‖w x‖-b x) 0
  have hf : ContinuousOn f O := (hw.norm.sub hb).sup continuousOn_const
  have hz : f =ᵐ[volume.restrict O] (fun _ => 0) := by
    filter_upwards [hae] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have he := Measure.eqOn_open_of_ae_eq hz hO hf continuousOn_const
  intro x hx
  have hle : ‖w x‖-b x≤0 :=
    (le_max_left (‖w x‖-b x) 0).trans_eq (he hx)
  exact sub_nonpos.mp hle

theorem continuous_reading_bound_of_ae_rough_correction
    {O : Set E} (hO : IsOpen O) (G P H V b : E → ℝ)
    (hw : ContinuousOn (fun x => G x-P x-H x) O)
    (hb : ContinuousOn b O)
    (hReading : (fun x => G x-P x+V x)=ᵐ[volume.restrict O] H)
    (hV : ∀ᵐ x ∂volume.restrict O,‖V x‖≤b x) :
    ∀ x∈O,‖G x-P x-H x‖≤b x := by
  apply norm_le_on_open_of_ae hO _ b hw hb
  filter_upwards [hReading,hV] with x hr hv
  have he : G x-P x-H x= -V x := by linarith only [hr]
  rw [he,norm_neg]
  exact hv

end WeightedCalderon.DistributionRegularity
