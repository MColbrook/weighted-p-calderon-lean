module

public import InteriorConformalClosure

/-! Actual boundary elimination from conformality only on the physical
interior. The actual original frontier is fixed, and the actual interior
is mapped to itself. Continuity of the Jacobian and a nonzero fixed
tangent derive the full boundary first jet. Genuine scalar Piola/Cauchy
then gives identity on an interior ball. Smoothness is required on a
neighborhood to form the boundary derivatives; exterior conformality is
not a hypothesis. This is a geometric part of manuscript Lemma 6.2
(2391–2409), leaving the actual gauge and nonlinear conormal matching
as separate source obligations. Author: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

 theorem interior_conformal_eqOn_id_near_actual_boundary (hn : 2 < n)
    (Ω U : Set (Space n)) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U ∩ Ω, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r ∩ Ω) := by
  have hFirst (x : Space n) (hx : x ∈ U ∩ e.source ∩ frontier Ω) :
      fderiv ℝ F x = ContinuousLinearMap.id ℝ (Space n) := by
    exact fderiv_id_at_boundary_of_interior_conformal (by omega) Ω U hU e he hei i hside
      F hF hconf hfix hmap x hx.1.1 hx.1.2 hx.2
  have hDP := hFirst P ⟨⟨hPU,hPe⟩,hP⟩
  have hJ : CalderonN.coordinateJacobian F P = 1 := by
    simp only [CalderonN.coordinateJacobian,hDP,CalderonN.coordinateMatrix_id]
  have hDinf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hEntries (a b : Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ CalderonN.coordinateJacobian F x a b) U := by
    simp only [CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn
      (hDinf.clm_apply contDiffOn_const)
  have hdetC : ContinuousAt (fun x ↦ (CalderonN.coordinateJacobian F x).det) P :=
    (CalderonN.contDiffOn_det_of_entries hEntries).continuousOn.continuousAt (hU.mem_nhds hPU)
  have hdetP : 0 < (CalderonN.coordinateJacobian F P).det := by rw [hJ,Matrix.det_one]; exact zero_lt_one
  have hdet : ∀ᶠ x in 𝓝 P, 0 < (CalderonN.coordinateJacobian F x).det :=
    hdetC.eventually (lt_mem_nhds hdetP)
  have hclose : ∀ᶠ x in 𝓝 P, ∀ j : Fin n,
      ‖coordinateRow F j x - CalderonN.axis j‖ < 1 / 2 := by
    apply Filter.eventually_all.mpr
    intro j
    have hrowC := (coordinateRow_contDiffOn U hU F hF j).continuousOn.continuousAt (hU.mem_nhds hPU)
    have hp : coordinateRow F j P = CalderonN.axis j := by simp [coordinateRow,hDP]
    have hlt : ‖coordinateRow F j P - CalderonN.axis j‖ < 1 / 2 := by rw [hp,sub_self,norm_zero]; norm_num
    exact (hrowC.sub continuousAt_const).norm.eventually (gt_mem_nhds hlt)
  have hUev : ∀ᶠ x in 𝓝 P, x ∈ U := hU.mem_nhds hPU
  have hEev : ∀ᶠ x in 𝓝 P, x ∈ e.source := e.open_source.mem_nhds hPe
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((hUev.and hEev).and (hdet.and hclose))
  have hBU : Metric.ball P r ⊆ U := fun x hx ↦ (hball hx).1.1
  have hBE : Metric.ball P r ⊆ e.source := fun x hx ↦ (hball hx).1.2
  have hPi := chart_coordinate_zero_at_frontier Ω e he i hside P hPe hP
  obtain ⟨t,ht,hBt,hEq⟩ := conformal_eqOn_id_near_chart_boundary_of_first_jet hn Ω
    (Metric.ball P r) hΩ Metric.isOpen_ball e he hei i hside F (hF.mono hBU)
    (fun x hx ↦ hconf x ⟨hBU hx.1,hx.2⟩) (fun x hx ↦ (hball hx.1).2.1)
    (fun x hx ↦ (hball hx).2.2)
    (fun x hx ↦ hfix ⟨hBU hx.1,hx.2⟩)
    (fun x hx ↦ hFirst x ⟨⟨hBU hx.1,hBE hx.1⟩,hx.2⟩)
    P (Metric.mem_ball_self hr) hPe hPi
  exact ⟨t,ht,hBt.trans hBU,hEq⟩

end WeightedCalderon.ConductivityMetric
