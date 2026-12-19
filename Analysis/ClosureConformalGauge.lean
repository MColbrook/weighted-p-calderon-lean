module

public import NearIdentityConformal

/-!
# Elimination of the actual conformal gauge at a closure point of a known overlap

The true derivative is the identity at that point by actual continuity and
actual equality on the open overlap. Its determinant stays positive and
each coordinate gradient stays close to its basis vector on a proved ball.
The preceding scalar Piola/FTC/Carleman proof therefore forces the actual
map to be the identity on that ball. No derivative, orientation, linearized
equation or gauge-elimination certificate is assumed. This is the interior
overlap case; boundary Cauchy-data elimination remains separate.
Author: Codex AI, with attribution preserved in the
imported calculus and actual unique-continuation proofs.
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

theorem fderiv_id_at_closure_of_open_overlap (U O : Set (Space n))
    (hU : IsOpen U) (hO : IsOpen O) (F : Space n → Space n)
    (hF : ContDiffOn ℝ ∞ F U) (hknown : EqOn F id O)
    (P : Space n) (hPU : P ∈ U) (hPO : P ∈ closure O) :
    fderiv ℝ F P = ContinuousLinearMap.id ℝ (Space n) := by
  have hD : ContinuousAt (fderiv ℝ F) P :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hPU)
  have he (y : Space n) (hy : y ∈ O) : fderiv ℝ F y = ContinuousLinearMap.id ℝ (Space n) := by
    have hg : F =ᶠ[𝓝 y] id := by
      filter_upwards [hO.mem_nhds hy] with z hz
      exact hknown hz
    have heq : fderiv ℝ F y = fderiv ℝ id y := hg.fderiv_eq
    simpa only [fderiv_id] using heq
  exact tendsto_nhds_unique_of_frequently_eq hD tendsto_const_nhds
    ((mem_closure_iff_frequently.mp hPO).mono he)

set_option maxHeartbeats 2000000 in
theorem conformal_eqOn_id_near_closure_of_open_overlap (hn : 2 < n)
    (U : Set (Space n)) (hU : IsOpen U) (F : Space n → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (O : Set (Space n)) (hO : IsOpen O) (hknown : EqOn F id O)
    (P : Space n) (hPU : P ∈ U) (hPO : P ∈ closure O) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r) := by
  have hDP := fderiv_id_at_closure_of_open_overlap U O hU hO F hF hknown P hPU hPO
  have hJ : CalderonN.coordinateJacobian F P = 1 := by
    simp only [CalderonN.coordinateJacobian,hDP,CalderonN.coordinateMatrix_id]
  have hDinf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hEntries (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ CalderonN.coordinateJacobian F x i j) U := by
    simp only [CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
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
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hUev.and (hdet.and hclose))
  have hBU : Metric.ball P r ⊆ U := fun x hx ↦ (hball hx).1
  have hinter : (O ∩ Metric.ball P r).Nonempty := by
    obtain ⟨x,hxO,hxB⟩ := ((mem_closure_iff_frequently.mp hPO).and_eventually (Metric.ball_mem_nhds P hr)).exists
    exact ⟨x,hxO,hxB⟩
  refine ⟨r,hr,hBU,?_⟩
  apply conformal_eqOn_id_of_close_rows_and_overlap hn (Metric.ball P r) Metric.isOpen_ball
    (Metric.isConnected_ball hr) F (hF.mono hBU)
    (fun x hx ↦ hconf x (hBU hx)) (fun x hx ↦ (hball hx).2.1)
    (fun x hx ↦ (hball hx).2.2) (O ∩ Metric.ball P r) (hO.inter Metric.isOpen_ball)
    hinter inter_subset_right
  intro x hx
  exact hknown hx.1

end WeightedCalderon.ConductivityMetric
