module
public import CappedChartPositionDerivative

/-! A common TRUE first jet for the actual weighted inverse-Jacobian factor
from ONLY the value and first-gradient budgets of b AT the physical point.
Fixed compact chart/inverse-Jacobian jets are constructed once before b.
The conclusion is pointwise conditional, so it requires no coefficient
bounds outside the true physical domain. No uniform Hessian of b.
Attributed reuse of actual compact C1 jets and Mathlib Frechet product,
composition, exponential and operator norm proofs. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter TopologicalSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_first_log_compact_chart_weight_jet_bound {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x))
    (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0 ≤ J1) :
    ∃ C : ℝ,0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ 1 b →
      ∀ y ∈ K,|b (E.symm y)| ≤ J0 → ‖gradient b (E.symm y)‖ ≤ J1 →
        ‖cappedChartWeight E b y‖ ≤ C ∧
        ‖fderiv ℝ (cappedChartWeight E b) y‖ ≤ C := by
  have hJ := contDiffOn_inverseChartJacobianWeight E hE hEi
  obtain ⟨BI,hBI,hIb⟩ := exists_actual_compact_C1_jet_bound
    K E.target hK E.open_target hKt (fun y => E.symm y)
    (hEi.of_le (by norm_num)).contDiffOn
  obtain ⟨BJ,hBJ,hJb⟩ := exists_actual_compact_C1_jet_bound
    K E.target hK E.open_target hKt (inverseChartJacobianWeight E) hJ
  let B := BI+BJ+1
  have hB : 0 < B := by dsimp only [B];linarith
  have hBI' : BI ≤ B := by dsimp only [B];linarith
  have hBJ' : BJ ≤ B := by dsimp only [B];linarith
  let H := Real.exp J0
  have hH : 0 < H := Real.exp_pos _
  let C := 1+H*(B+B^2*J1)
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro b hb y hy hb0 hb1
  have hbDiff := hb.differentiable_one (E.symm y)
  have hIDiff := (hEi.of_le (by norm_num) : ContDiff ℝ 1 (fun y => E.symm y)).differentiable_one y
  have hJDiff := (hJ.contDiffAt (E.open_target.mem_nhds (hKt hy))).differentiableAt (by simp)
  have he : Real.exp (b (E.symm y)) ≤ H :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hb0)
  have hDb : ‖fderiv ℝ b (E.symm y)‖ ≤ J1 := by
    apply (fderiv ℝ b (E.symm y)).opNorm_le_bound hJ1
    intro v
    rw [hbDiff.hasGradientAt.fderiv_apply]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hb1 (norm_nonneg v))
  have hDI : ‖fderiv ℝ (fun y => E.symm y) y‖ ≤ B :=
    (hIb y hy).2.trans hBI'
  have hW0 : ‖inverseChartJacobianWeight E y‖ ≤ B :=
    (hJb y hy).1.trans hBJ'
  have hDW : ‖fderiv ℝ (inverseChartJacobianWeight E) y‖ ≤ B :=
    (hJb y hy).2.trans hBJ'
  have hDcomp : ‖(fderiv ℝ b (E.symm y)).comp
      (fderiv ℝ (fun y => E.symm y) y)‖ ≤ J1*B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hDb hDI
      (norm_nonneg _) hJ1)
  have hExp := (hbDiff.hasFDerivAt.comp y hIDiff.hasFDerivAt).exp
  have hProd := hExp.mul hJDiff.hasFDerivAt
  have hNormExp : ‖Real.exp (b (E.symm y))‖ ≤ H := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using he
  have hValue : ‖cappedChartWeight E b y‖ ≤ H*B := by
    unfold cappedChartWeight
    rw [norm_mul]
    exact mul_le_mul hNormExp hW0 (norm_nonneg _) hH.le
  have hDeriv : ‖fderiv ℝ (cappedChartWeight E b) y‖ ≤
      H*B+B*(H*(J1*B)) := by
    rw [show fderiv ℝ (cappedChartWeight E b) y=
      Real.exp (b (E.symm y)) • fderiv ℝ (inverseChartJacobianWeight E) y+
      inverseChartJacobianWeight E y •
        (Real.exp (b (E.symm y)) •
          ((fderiv ℝ b (E.symm y)).comp
            (fderiv ℝ (fun y => E.symm y) y))) from hProd.fderiv]
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    exact add_le_add
      (mul_le_mul hNormExp hDW (norm_nonneg _) hH.le)
      (mul_le_mul hW0
        (mul_le_mul hNormExp hDcomp (norm_nonneg _) hH.le)
        (by positivity) hB.le)
  constructor
  · apply hValue.trans
    dsimp only [C]
    nlinarith [mul_nonneg hH.le (mul_nonneg (sq_nonneg B) hJ1)]
  · apply hDeriv.trans
    dsimp only [C]
    nlinarith

end WeightedCalderon.CriticalRegularity
