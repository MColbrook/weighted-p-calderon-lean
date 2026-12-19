module

public import LocalContinuousRepresentativeGluing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! One actual scalar C1 representative and its ONE actual continuous gradient
are glued from local C1 representatives of the SAME base and weak gradient.
Open-overlap AE uniqueness supplies the genuine function germs and derivative
identities. Codex AI; reuses Mathlib's actual germ
congruence for ContDiffAt and HasFDerivAt, with no ambient jet certificate. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_C1_representative_of_actual_local_C1_representatives {n : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hLocal : ∀ x ∈ O, ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < r ∧ Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball x r) ∧
      v =ᵐ[volume.restrict (ball x r)] u ∧ G =ᵐ[volume.restrict (ball x r)] g ∧
      ∀ y ∈ ball x r, HasFDerivAt v (innerSL ℝ (G y)) y) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn v O ∧ ContinuousOn G O ∧ ContDiffOn ℝ 1 v O ∧
      v =ᵐ[volume.restrict O] u ∧ G =ᵐ[volume.restrict O] g ∧
      ∀ x ∈ O, HasFDerivAt v (innerSL ℝ (G x)) x := by
  classical
  obtain ⟨v,hv,hva⟩ :=
    exists_continuous_representative_of_actual_local_representatives O hO u (by
      intro x hx
      obtain ⟨r,v,G,hr,hv,hG,hC,hva,hGa,hD⟩ := hLocal x hx
      exact ⟨r,v,hr,hv,hva⟩)
  obtain ⟨G,hG,hGa⟩ :=
    exists_continuous_representative_of_actual_local_representatives O hO g (by
      intro x hx
      obtain ⟨r,v,G,hr,hv,hG,hC,hva,hGa,hD⟩ := hLocal x hx
      exact ⟨r,G,hr,hG,hGa⟩)
  have hAt : ∀ x ∈ O, ContDiffAt ℝ 1 v x ∧ HasFDerivAt v (innerSL ℝ (G x)) x := by
    intro x hx
    obtain ⟨r,vl,Gl,hr,hvl,hGl,hCl,hvla,hGla,hDl⟩ := hLocal x hx
    let V := O ∩ ball x r
    have hV : IsOpen V := hO.inter isOpen_ball
    have hxV : x ∈ V := ⟨hx,mem_ball_self hr⟩
    have hveq : v =ᵐ[volume.restrict V] vl :=
      (hva.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        (hvla.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
    have hGeq : G =ᵐ[volume.restrict V] Gl :=
      (hGa.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        (hGla.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm
    have hvPoint : EqOn v vl V :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hveq hV (hv.mono inter_subset_left) hvl.continuousOn
    have hGPoint : EqOn G Gl V :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hGeq hV (hG.mono inter_subset_left) hGl.continuousOn
    have he : v =ᶠ[nhds x] vl := Filter.eventually_of_mem (hV.mem_nhds hxV)
      (fun y hy => hvPoint hy)
    refine ⟨(hCl.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).congr_of_eventuallyEq he,?_⟩
    rw [hGPoint hxV]
    exact (hDl x (mem_ball_self hr)).congr_of_eventuallyEq he
  exact ⟨v,G,hv,hG,(fun x hx => (hAt x hx).1.contDiffWithinAt),hva,hGa,
    fun x hx => (hAt x hx).2⟩

end WeightedCalderon.CriticalRegularity
