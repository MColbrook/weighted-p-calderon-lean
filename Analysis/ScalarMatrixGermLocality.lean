module
public import ScalarMatrixCompactSupport
public import SmoothCompactFunctionGerm
import Mathlib.Tactic

/-! Genuine coefficient germ locality and support of the literal scalar matrix
test divergence. No smoothness is needed for the coefficients in the zero
outside-support statement. New assembly: Codex AI.
Mathlib/PDEAtlas Apache-2.0 local derivative and support calculus is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalarMatrixNegativeDivergence_coeff_germ
    (a b : Fin n → Fin n → E → ℝ) (u : E → ℝ) (x : E)
    (hab : ∀ i j,a i j =ᶠ[𝓝 x] b i j) :
    scalarMatrixNegativeDivergence a u x = scalarMatrixNegativeDivergence b u x := by
  unfold scalarMatrixNegativeDivergence
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply PDE.partialDeriv_eq_of_fderiv_eq
  exact ((hab i j).mul (Filter.EventuallyEq.rfl :
    PDE.partialDeriv j u =ᶠ[𝓝 x] PDE.partialDeriv j u)).fderiv_eq (𝕜 := ℝ)

theorem scalarMatrixNegativeDivergence_zero_off_tsupport
    (a : Fin n → Fin n → E → ℝ) (phi : E → ℝ) (x : E)
    (hx : x ∉ tsupport phi) :
    scalarMatrixNegativeDivergence a phi x = 0 := by
  unfold scalarMatrixNegativeDivergence
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hs : Function.support (fun y => a i j y * PDE.partialDeriv j phi y) ⊆ tsupport phi := by
    intro y hy
    by_contra hout
    have hz : PDE.partialDeriv j phi y = 0 := by
      change (fderiv ℝ phi y) (EuclideanSpace.single j 1) = 0
      rw [fderiv_of_notMem_tsupport ℝ hout]
      rfl
    apply hy
    change a i j y * PDE.partialDeriv j phi y = 0
    rw [hz,mul_zero]
  have ht : tsupport (fun y => a i j y * PDE.partialDeriv j phi y) ⊆ tsupport phi :=
    closure_minimal hs (isClosed_tsupport _)
  have hnot : x ∉ tsupport (fun y => a i j y * PDE.partialDeriv j phi y) :=
    fun h => hx (ht h)
  have hfd : fderiv ℝ (fun y => a i j y * PDE.partialDeriv j phi y) x = 0 :=
    fderiv_of_notMem_tsupport ℝ hnot
  change -(fderiv ℝ (fun y => a i j y * PDE.partialDeriv j phi y) x) (EuclideanSpace.single i 1) = 0
  rw [hfd]
  simp only [ContinuousLinearMap.zero_apply,neg_zero]

end WeightedCalderon.DistributionRegularity
