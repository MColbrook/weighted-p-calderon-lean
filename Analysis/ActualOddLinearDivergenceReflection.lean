module
public import NativeParityLpProduct
public import ActualReflectedFluxAllTests
import Mathlib.Tactic

/-! Actual odd reflection of the complete linear divergence equation.
The L-infinity coefficient matrix is reflected with the genuine tensor signs,
the H10 state with opposite derivative parity, and the forcing with flux parity.
The proof DERIVES the whole-space equation for EVERY H10 test from the actual
upper-halfspace equation. Neither a reflected equation nor a cross-coefficient
continuity certificate is supplied. Reuse: attributed pinned Sobolev reflection,
Lp product, real trace-kernel, all-test density and coefficient-form proofs.
New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeNormalParity {n : ℕ} [Fact (0 < n)] (i : Fin n) : Bool :=
  decide (i = PDE.Common.lastIndex (n := n))

def nativeOddCoefficientReflection {n : ℕ} [Fact (0 < n)]
    (a : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n)) (i j : Fin n) :
    DerivLp n ∞ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  nativeParityExtend (nativeNormalParity i == nativeNormalParity j) (a i j)

theorem nativeOddH10_coordinate_parity {n : ℕ} [Fact (0 < n)]
    (U : H10SpaceOn n (HalfSpace.upper n)) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) =
      nativeParityExtend (nativeNormalParity i) (derivCoordCLM i U) := by
  rw [nativeOddH10_coordinate]
  by_cases hi : i = PDE.Common.lastIndex (n := n) <;>
    simp [nativeNormalParity, nativeParityExtend, hi, derivCoordCLM_apply,
      wkpCoordinateCLM_apply]

theorem nativeOddFluxReflection_parity {n : ℕ} [Fact (0 < n)]
    (F : Fin n → DerivLp n 2 (HalfSpace.upper n)) (i : Fin n) :
    nativeOddFluxReflection F i = nativeParityExtend (nativeNormalParity i) (F i) := by
  by_cases hi : i = PDE.Common.lastIndex (n := n) <;>
    simp [nativeOddFluxReflection, nativeNormalParity, nativeParityExtend, hi]

theorem actual_reflected_coefficient_gradient_row {n : ℕ} [Fact (0 < n)]
    (a : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
    (U : H10SpaceOn n (HalfSpace.upper n)) (i j : Fin n) :
    multiplicationCoefficientOperator (nativeOddCoefficientReflection a) i j
      (wkpCoordinateCLM (singleDerivIndex n j) (nativeOddH10 U)) =
    nativeParityExtend (nativeNormalParity i)
      (multiplicationCoefficientOperator a i j (derivCoordCLM j U)) := by
  rw [multiplicationCoefficientOperator_apply, nativeOddH10_coordinate_parity]
  have hb : ((nativeNormalParity i == nativeNormalParity j) == nativeNormalParity j) =
      nativeNormalParity i := by
    cases nativeNormalParity i <;> cases nativeNormalParity j <;> rfl
  simpa only [nativeOddCoefficientReflection, hb, multiplicationCoefficientOperator_apply]
    using (nativeParityExtend_lp_product
      (nativeNormalParity i == nativeNormalParity j) (nativeNormalParity j)
      (a i j) (derivCoordCLM j U)).symm

theorem actual_odd_linear_divergence_reflection {m : ℕ} [Fact (0 < m+1)]
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hU : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      variableCoeffForm (multiplicationCoefficientOperator a) U v =
        ∑ i, ⟪F i, derivCoordCLM i v⟫_ℝ) :
    ∀ v : H10SpaceOn (m+1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))),
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (nativeOddCoefficientReflection a))
        (nativeOddH10 U) v =
          ∑ i, ⟪nativeOddFluxReflection F i, derivCoordCLM i v⟫_ℝ := by
  let Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun i => (∑ j, multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i
  have hQ : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      ∑ i, ⟪Q i, derivCoordCLM i v⟫_ℝ = 0 := by
    intro v
    simp only [Q, inner_sub_left, sum_inner, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [variableCoeffForm_apply] using hU v
  have hRow (i : Fin (m+1)) :
      (∑ j, multiplicationCoefficientOperator (nativeOddCoefficientReflection a) i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeOddH10 U))) -
        nativeOddFluxReflection F i = nativeOddFluxReflection Q i := by
    simp only [nativeOddFluxReflection_parity, Q, map_sub, map_sum,
      actual_reflected_coefficient_gradient_row]
  intro v
  rw [interiorVariableCoeffForm_apply]
  apply sub_eq_zero.mp
  calc
    _ = ∑ i, ⟪(∑ j,
        multiplicationCoefficientOperator (nativeOddCoefficientReflection a) i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeOddH10 U))) -
        nativeOddFluxReflection F i, derivCoordCLM i v⟫_ℝ := by
      simp only [inner_sub_left, sum_inner, Finset.sum_sub_distrib]
    _ = ∑ i, ⟪nativeOddFluxReflection Q i, derivCoordCLM i v⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRow i]
    _ = 0 := actual_reflected_flux_all_H10_identity Q hQ v

end WeightedCalderon.CriticalRegularity
