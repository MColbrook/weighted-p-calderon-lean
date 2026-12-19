module
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! Actual AE lower bounds from true local continuous representatives.
Representatives may be chosen separately at each centre. Their actual AE
agreement with the SAME weak field and continuity force equality on every
overlap. A genuine countable subcover then gives one AE lower bound on the
entire measurable set. No global representative or uniform-radius certificate
is assumed. Codex AI; Mathlib open-measure uniqueness,
Lindelof countable-cover and AE-union proofs reused with attribution. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem ae_norm_lower_of_actual_local_continuous_point_floors
    {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S)
    (g : EuclideanSpace ℝ (Fin n) → F) (c : ℝ)
    (hLocal : ∀ x∈S,∃ (r : ℝ) (G : EuclideanSpace ℝ (Fin n) → F),
      0<r ∧ Continuous G ∧
      G=ᵐ[volume.restrict (ball x r)] g ∧ c≤‖G x‖) :
    ∀ᵐ x ∂volume.restrict S,c≤‖g x‖ := by
  classical
  choose r G hr hCont hAE hLower using (fun x : S => hLocal x x.property)
  have hEach : ∀ i : S,∀ᵐ y ∂volume.restrict (ball (i : EuclideanSpace ℝ (Fin n)) (r i)),
      y∈S → c≤‖g y‖ := by
    intro i
    filter_upwards [hAE i,ae_restrict_mem isOpen_ball.measurableSet] with y hy hyBall hyS
    let j : S := ⟨y,hyS⟩
    let O := ball (i : EuclideanSpace ℝ (Fin n)) (r i)∩
      ball (j : EuclideanSpace ℝ (Fin n)) (r j)
    have hBoth : G i=ᵐ[volume.restrict O] G j :=
      ((hAE i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        ((hAE j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
    have hEq : EqOn (G i) (G j) O :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hBoth (isOpen_ball.inter isOpen_ball)
        (hCont i).continuousOn (hCont j).continuousOn
    have hAt : G i y=G j y := hEq ⟨hyBall,mem_ball_self (hr j)⟩
    rw [←hy,hAt]
    exact hLower j
  obtain ⟨t,ht,hCover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
      (fun i : S => ball (i : EuclideanSpace ℝ (Fin n)) (r i))
      (fun _ => isOpen_ball) (by
        intro x hx
        exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  have hUnion : ∀ᵐ y ∂volume.restrict
      (⋃ i∈t,ball (i : EuclideanSpace ℝ (Fin n)) (r i)),y∈S → c≤‖g y‖ :=
    (ae_restrict_biUnion_iff
      (fun i : S => ball (i : EuclideanSpace ℝ (Fin n)) (r i)) ht
      (fun y => y∈S → c≤‖g y‖)).mpr (fun i _ => hEach i)
  have hOnS := hUnion.filter_mono (ae_mono (Measure.restrict_mono hCover le_rfl))
  filter_upwards [hOnS,ae_restrict_mem hS] with x hx hxS
  exact hx hxS

end WeightedCalderon.CriticalRegularity
