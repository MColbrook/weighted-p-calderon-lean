module
public import ActualTangentialH10LinearizedEquation
/-! Actual Lp values of the constructed differentiated divergence load.
The finite sum, coefficient multiplication, subtraction and Kronecker source
are read using their genuine almost-everywhere identities. No pointwise
representative of an Lp class is treated as definitionally canonical.
Reuse Mathlib/PDEAtlas Lp APIs, attributed in imports. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actual_native_linearized_forcing_value_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (k i : Fin n) (T : Wkp0SpaceOn n 1 2 Ω)
    (a : Fin n → Fin n → DerivLp n ∞ Ω) :
    (((∑ j,multiplicationCoefficientOperator a i j (derivCoordCLM j T)) -
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) -
          (if i=k then f else 0) : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x =>
        (∑ j,a i j x*derivCoordCLM j T x) -
          wkpCoordinateCLM (singleDerivIndex n k) (Q i) x -
            (if i=k then f x else 0) := by
  classical
  let P (j : Fin n) : DerivLp n 2 Ω :=
    multiplicationCoefficientOperator a i j (derivCoordCLM j T)
  let S : DerivLp n 2 Ω := ∑ j,P j
  let D : DerivLp n 2 Ω := if i=k then f else 0
  let H : DerivLp n 2 Ω := wkpCoordinateCLM (singleDerivIndex n k) (Q i)
  have hD : (D : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => if i=k then f x else 0 := by
    by_cases hik : i=k
    · simp only [D,hik,ite_true]
      exact Filter.EventuallyEq.rfl
    · simp only [D,hik,ite_false]
      exact Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)
  have hP := ae_all_iff.mpr fun j =>
    multiplicationCoefficientOperator_apply_ae a i j (derivCoordCLM j T)
  filter_upwards [Lp.coeFn_sub (S-H) D,Lp.coeFn_sub S H,
    Lp.coeFn_fun_finsetSum Finset.univ P,hP,hD] with x hOuter hInner hSum hProd hDelta
  change (S-H-D) x = _
  change S x = ∑ j,P j x at hSum
  change (S-H-D) x = (S-H) x-D x at hOuter
  change (S-H) x = S x-H x at hInner
  rw [hOuter,hInner,hSum,hDelta]
  congr 2
  exact Finset.sum_congr rfl fun j _ => hProd j

end WeightedCalderon.CriticalRegularity
