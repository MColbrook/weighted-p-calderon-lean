module

public import BoundaryConformalFirstJet

/-! Conformality extends from the true interior to the actual original
frontier by continuity of the actual Jacobian, using a fixed continuous
row-square factor. A nonzero fixed tangent forces that factor to be
positive; no exterior conformality or derivative-invertibility premise is
needed. Together with the actual chart/side derivative proof this derives
the true full first jet from interior-only conformality. The existing
whole-neighborhood endpoint is left unchanged.
Author: Codex AI. Reuse: pinned Mathlib continuity,
closure, matrix, Hilbert-adjoint and the attributed actual chart proofs. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem coisometry_factor_pos_of_nonzero_fixed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (μ : ℝ) (hμ : 0 ≤ μ)
    (hconf : ∀ z : E, D (D.adjoint z) = μ • z)
    (w : E) (hw : w ≠ 0) (hfixed : D w = w) : 0 < μ := by
  have hne : μ ≠ 0 := by
    intro hz
    have hAdj (z : E) : D.adjoint z = 0 := by
      apply norm_eq_zero.mp
      have hs : ‖D.adjoint z‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq,D.adjoint_inner_right,hconf,hz,zero_smul,inner_zero_left]
      exact sq_eq_zero_iff.mp hs
    have hs : ‖w‖ ^ 2 = 0 := by
      calc
        _ = ⟪D w,w⟫_ℝ := by rw [hfixed,real_inner_self_eq_norm_sq]
        _ = ⟪w,D.adjoint w⟫_ℝ := (D.adjoint_inner_right w w).symm
        _ = 0 := by rw [hAdj,inner_zero_right]
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
  exact lt_of_le_of_ne hμ (Ne.symm hne)

variable {n : ℕ} [NeZero n]

/-- A fixed continuous scalar read directly from the actual Jacobian. -/
def jacobianConformalFactor (F : Space n → Space n) (x : Space n) : ℝ :=
  (CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ) 0 0

 theorem jacobianConformalFactor_nonneg (F : Space n → Space n) (x : Space n) :
    0 ≤ jacobianConformalFactor F x := by
  unfold jacobianConformalFactor
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

 theorem jacobian_conformal_on_interior_closure
    (Ω U : Set (Space n)) (hU : IsOpen U) (F : Space n → Space n)
    (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U ∩ Ω, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (P : Space n) (hPU : P ∈ U) (hPcl : P ∈ closure Ω) :
    CalderonN.coordinateJacobian F P * (CalderonN.coordinateJacobian F P)ᵀ =
      jacobianConformalFactor F P • (1 : CalderonN.Mat n) := by
  have hDinf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hEntries (a b : Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ CalderonN.coordinateJacobian F x a b) U := by
    simp only [CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn
      (hDinf.clm_apply contDiffOn_const)
  have hc (a b : Fin n) : ContinuousAt (fun x ↦
      (CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ) a b) P := by
    change ContinuousAt (fun x ↦ ∑ k : Fin n,
      CalderonN.coordinateJacobian F x a k * CalderonN.coordinateJacobian F x b k) P
    exact tendsto_finsetSum _ fun k _ ↦
      ((hEntries a k).continuousOn.continuousAt (hU.mem_nhds hPU)).mul
        ((hEntries b k).continuousOn.continuousAt (hU.mem_nhds hPU))
  have hknown (x : Space n) (hx : x ∈ U ∩ Ω) :
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        jacobianConformalFactor F x • (1 : CalderonN.Mat n) := by
    obtain ⟨s,hs,hM⟩ := hconf x hx
    have hfactor : jacobianConformalFactor F x = s^2 := by
      have hh := congrArg (fun M : CalderonN.Mat n ↦ M 0 0) hM
      simpa only [jacobianConformalFactor,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,ite_true,mul_one] using hh
    rwa [hfactor]
  have hUev : ∀ᶠ x in 𝓝 P, x ∈ U := hU.mem_nhds hPU
  apply Matrix.ext
  intro a b
  change (CalderonN.coordinateJacobian F P * (CalderonN.coordinateJacobian F P)ᵀ) a b =
    jacobianConformalFactor F P * (1 : CalderonN.Mat n) a b
  apply tendsto_nhds_unique_of_frequently_eq (hc a b) ((hc 0 0).mul continuousAt_const)
  exact ((mem_closure_iff_frequently.mp hPcl).and_eventually hUev).mono fun x hx ↦ by
    have hh := congrArg (fun M : CalderonN.Mat n ↦ M a b) (hknown x ⟨hx.2,hx.1⟩)
    exact hh

 theorem fderiv_id_at_boundary_of_interior_conformal
    (hn : 2 ≤ n) (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U ∩ Ω, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    fderiv ℝ F P = ContinuousLinearMap.id ℝ (Space n) := by
  have hPi := chart_coordinate_zero_at_frontier Ω e he i hside P hPe hP
  obtain ⟨ell,v,w,hv,hw,hwne,htan,hinward⟩ := actual_boundary_normal_data hn Ω U hU
    e he hei i hside F hF hfix hmap P hPU hPe hP hPi
  let D := fderiv ℝ F P
  let μ := jacobianConformalFactor F P
  have hM := jacobian_conformal_on_interior_closure Ω U hU F hF hconf P hPU hP.1
  have hDD : D.comp D.adjoint = μ • ContinuousLinearMap.id ℝ (Space n) := by
    apply coordinateMatrix_injective
    simpa only [CalderonN.coordinateMatrix_comp,coordinateMatrix_adjoint,coordinateMatrix_smul,
      CalderonN.coordinateMatrix_id,CalderonN.coordinateJacobian,D,μ] using hM
  have hDDv (z : Space n) : D (D.adjoint z) = μ • z :=
    congrArg (fun L : Space n →L[ℝ] Space n ↦ L z) hDD
  have hμ : 0 < μ := coisometry_factor_pos_of_nonzero_fixed D μ
    (jacobianConformalFactor_nonneg F P) hDDv w hwne (htan w hw)
  exact conformal_id_of_fixed_hyperplane D μ hμ hDDv ell v w hv hw hwne htan hinward

end WeightedCalderon.ConductivityMetric
