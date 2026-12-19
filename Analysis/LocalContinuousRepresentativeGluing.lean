module

public import LocalContinuousPointFloorAE

/-! A single actual continuous representative is constructed from genuine
local representatives of the SAME weak field. Actual open-overlap uniqueness
gives pointwise compatibility, and a genuine countable subcover gives the one
AE equality. No global representative or uniform radius is assumed.
Codex AI; reuses Mathlib open-measure uniqueness,
Lindelof and AE-union proofs through the attributed prior local-floor assembly. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_continuous_representative_of_actual_local_representatives
    {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (g : EuclideanSpace ℝ (Fin n) → F)
    (hLocal : ∀ x ∈ O, ∃ (r : ℝ) (G : EuclideanSpace ℝ (Fin n) → F),
      0 < r ∧ Continuous G ∧ G =ᵐ[volume.restrict (ball x r)] g) :
    ∃ G : EuclideanSpace ℝ (Fin n) → F,
      ContinuousOn G O ∧ G =ᵐ[volume.restrict O] g := by
  classical
  choose r G hr hCont hAE using (fun x : O => hLocal x x.property)
  let v : EuclideanSpace ℝ (Fin n) → F := fun x =>
    if hx : x ∈ O then G ⟨x,hx⟩ x else 0
  have hAgree (i : O) : EqOn v (G i) (O ∩ ball (i : EuclideanSpace ℝ (Fin n)) (r i)) := by
    intro y hy
    let j : O := ⟨y,hy.1⟩
    let V := ball (i : EuclideanSpace ℝ (Fin n)) (r i) ∩
      ball (j : EuclideanSpace ℝ (Fin n)) (r j)
    have hBoth : G i =ᵐ[volume.restrict V] G j :=
      ((hAE i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        ((hAE j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
    have hEq : EqOn (G i) (G j) V :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hBoth (isOpen_ball.inter isOpen_ball)
        (hCont i).continuousOn (hCont j).continuousOn
    have hh : G i y = G j y := hEq ⟨hy.2,mem_ball_self (hr j)⟩
    simpa only [v,dif_pos hy.1,j] using hh.symm
  have hv : ContinuousOn v O := by
    intro x hx
    let i : O := ⟨x,hx⟩
    have he : v =ᶠ[nhds x] G i := by
      filter_upwards [hO.mem_nhds hx,isOpen_ball.mem_nhds (mem_ball_self (hr i))] with y hyO hyB
      exact hAgree i ⟨hyO,hyB⟩
    have hvc : ContinuousAt v x := by
      change Tendsto v (nhds x) (nhds (v x))
      rw [he.self_of_nhds]
      exact (hCont i).continuousAt.congr' he.symm
    exact hvc.continuousWithinAt
  have hEach (i : O) : ∀ᵐ y ∂volume.restrict (ball (i : EuclideanSpace ℝ (Fin n)) (r i)),
      y ∈ O → v y = g y := by
    filter_upwards [hAE i,ae_restrict_mem isOpen_ball.measurableSet] with y hy hyB hyO
    exact (hAgree i ⟨hyO,hyB⟩).trans hy
  obtain ⟨t,ht,hCover⟩ :=
    (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover
      (fun i : O => ball (i : EuclideanSpace ℝ (Fin n)) (r i))
      (fun _ => isOpen_ball) (by
        intro x hx
        exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  have hUnion : ∀ᵐ y ∂volume.restrict
      (⋃ i ∈ t, ball (i : EuclideanSpace ℝ (Fin n)) (r i)), y ∈ O → v y = g y :=
    (ae_restrict_biUnion_iff
      (fun i : O => ball (i : EuclideanSpace ℝ (Fin n)) (r i)) ht
      (fun y => y ∈ O → v y = g y)).mpr (fun i _ => hEach i)
  refine ⟨v,hv,?_⟩
  have hOnO := hUnion.filter_mono (ae_mono (Measure.restrict_mono hCover le_rfl))
  filter_upwards [hOnO,ae_restrict_mem hO.measurableSet] with x hx hxO
  exact hx hxO

end WeightedCalderon.CriticalRegularity
