module

public import BoundaryChartDerivative
public import ConformalTangentAlgebra
public import BoundaryConformalCauchy

/-! True identity first jets and local boundary elimination of a conformal
coordinate map. Identity on the actual original frontier supplies its
tangential derivatives through genuine chart curves. Interior-side
preservation supplies a one-sided normal derivative inequality. The
proved conformal hyperplane algebra then forces the complete actual
Frechet derivative to be the identity, without an orientation/first-jet
certificate. Continuity constructs the needed near-identity neighborhood
and positive orientation, then the actual scalar Piola/Cauchy proof gives
identity on the original physical interior side. Background conormal
matching and existence of the actual conformal gauge remain separate
source obligations. Author: Codex AI.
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

 theorem chart_coordinate_zero_at_frontier
    (Ω : Set (Space n)) (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (P : Space n) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) : e P i = 0 := by
  have hnear : ∀ᶠ y in 𝓝 P, y ∈ Ω ↔ 0 < e y i := by
    filter_upwards [e.open_source.mem_nhds hPe] with y hy
    exact hside y hy
  have hc : ContinuousAt (fun y : Space n ↦ e y i) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp he.continuous).continuousAt
  have hcl : P ∈ closure Ω ∩ closure Ωᶜ := by
    rwa [← frontier_eq_closure_inter_closure]
  have hle : e P i ≤ 0 := le_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.2).and_eventually hnear).mono (fun y hy ↦
      le_of_not_gt (fun h ↦ hy.1 (hy.2.mpr h))))
  have hge : 0 ≤ e P i := ge_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.1).and_eventually hnear).mono (fun y hy ↦
      (hy.2.mp hy.1).le))
  exact le_antisymm hle hge

 theorem fderiv_id_at_actual_conformal_boundary
    (hn : 2 ≤ n) (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω)
    (scale : ℝ) (hs : 0 < scale)
    (hconf : CalderonN.coordinateJacobian F P * (CalderonN.coordinateJacobian F P)ᵀ =
      scale ^ 2 • (1 : CalderonN.Mat n)) :
    fderiv ℝ F P = ContinuousLinearMap.id ℝ (Space n) := by
  have hPi := chart_coordinate_zero_at_frontier Ω e he i hside P hPe hP
  obtain ⟨ell,v,w,hv,hw,hwne,htan,hinward⟩ := actual_boundary_normal_data hn Ω U hU
    e he hei i hside F hF hfix hmap P hPU hPe hP hPi
  let D := fderiv ℝ F P
  have hDD : D.comp D.adjoint = scale ^ 2 • ContinuousLinearMap.id ℝ (Space n) := by
    apply coordinateMatrix_injective
    simpa only [CalderonN.coordinateMatrix_comp,coordinateMatrix_adjoint,coordinateMatrix_smul,
      CalderonN.coordinateMatrix_id,CalderonN.coordinateJacobian,D] using hconf
  exact conformal_id_of_fixed_hyperplane D (scale ^ 2) (sq_pos_of_pos hs)
    (fun z ↦ congrArg (fun L : Space n →L[ℝ] Space n ↦ L z) hDD)
    ell v w hv hw hwne htan hinward

 theorem conformal_eqOn_id_near_actual_boundary (hn : 2 < n)
    (Ω U : Set (Space n)) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r ∩ Ω) := by
  have hFirst (x : Space n) (hx : x ∈ U ∩ e.source ∩ frontier Ω) :
      fderiv ℝ F x = ContinuousLinearMap.id ℝ (Space n) := by
    obtain ⟨s,hs,hcs⟩ := hconf x hx.1.1
    exact fderiv_id_at_actual_conformal_boundary (by omega) Ω U hU e he hei i hside F hF hfix hmap
      x hx.1.1 hx.1.2 hx.2 s hs hcs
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
    (fun x hx ↦ hconf x (hBU hx.1)) (fun x hx ↦ (hball hx.1).2.1)
    (fun x hx ↦ (hball hx).2.2)
    (fun x hx ↦ hfix ⟨hBU hx.1,hx.2⟩)
    (fun x hx ↦ hFirst x ⟨⟨hBU hx.1,hBE hx.1⟩,hx.2⟩)
    P (Metric.mem_ball_self hr) hPe hPi
  exact ⟨t,ht,hBt.trans hBU,hEq⟩

end WeightedCalderon.ConductivityMetric
