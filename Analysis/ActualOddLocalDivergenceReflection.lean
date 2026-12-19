module
public import LocalFluxAllTests
public import ActualOddLinearDivergenceReflection
import Mathlib.Tactic

/-! Genuine odd reflection of a LOCAL original divergence equation.
The upper equation is tested only in the actual boundary ball. The constructed
whole-ball equation retains EVERY H10 test, using the real zero extension of
that test and the genuine coefficient/forcing restriction identities.
No global halfspace equation is asserted from a cutoff-core equation.
PDEAtlas zero extension, Mathlib Lp pairings and the attributed actual signed
reflection row proofs are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_odd_linear_divergence_reflection_local_ball
    {m : ℕ} [Fact (0 < m+1)]
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P ∈ HalfSpace.boundary (m+1))
    (R : ℝ)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hLocal : ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤,
      tsupport ψ.toFun ⊆ ball P R →
      (∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) →
      (∑ i, ∫ x,
        ((∑ j, multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i) x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) x
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) = 0) :
    ∀ V : H10SpaceOn (m+1) (ball P R),
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (fun i j =>
          restrictDerivLp (Set.subset_univ (ball P R))
            (nativeOddCoefficientReflection a i j)))
        (restrictCLM isOpen_ball.measurableSet (Set.subset_univ (ball P R))
          (nativeOddH10 U)) V =
      ∑ i, ⟪restrictDerivLp (Set.subset_univ (ball P R))
        (nativeOddFluxReflection F i),derivCoordCLM i V⟫_ℝ := by
  let Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun i => (∑ j, multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i
  have hQ := actual_reflected_flux_local_all_H10_ball P hP R Q hLocal
  have hRow (i : Fin (m+1)) :
      (∑ j, multiplicationCoefficientOperator (nativeOddCoefficientReflection a) i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeOddH10 U))) -
        nativeOddFluxReflection F i = nativeOddFluxReflection Q i := by
    simp only [nativeOddFluxReflection_parity,Q,map_sub,map_sum,
      actual_reflected_coefficient_gradient_row]
  intro V
  let hsub : ball P R ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) :=
    Set.subset_univ _
  let Vbig : H10SpaceOn (m+1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) :=
    ZeroTrace.zeroExtendH10ToSuperset isOpen_ball isOpen_univ hsub V
  have hPairQ :
      (∑ i, ⟪nativeOddFluxReflection Q i,derivCoordCLM i Vbig⟫_ℝ) = 0 := by
    have he :
        (∑ i, ⟪nativeOddFluxReflection Q i,derivCoordCLM i Vbig⟫_ℝ) =
        ∑ i, ⟪restrictDerivLp hsub (nativeOddFluxReflection Q i),derivCoordCLM i V⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      exact ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
        isOpen_ball isOpen_univ hsub (nativeOddFluxReflection Q i) V (singleDerivIndex (m+1) i)
    exact he.trans (hQ V)
  have hPairF :
      (∑ i, ⟪nativeOddFluxReflection F i,derivCoordCLM i Vbig⟫_ℝ) =
      ∑ i, ⟪restrictDerivLp hsub (nativeOddFluxReflection F i),derivCoordCLM i V⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i _
    exact ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
      isOpen_ball isOpen_univ hsub (nativeOddFluxReflection F i) V (singleDerivIndex (m+1) i)
  rw [interiorVariableCoeffForm_restrict isOpen_ball isOpen_univ hsub]
  rw [← hPairF]
  apply sub_eq_zero.mp
  calc
    _ = ∑ i, ⟪(∑ j,
        multiplicationCoefficientOperator (nativeOddCoefficientReflection a) i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeOddH10 U))) -
        nativeOddFluxReflection F i,derivCoordCLM i Vbig⟫_ℝ := by
      simp only [interiorVariableCoeffForm_apply,inner_sub_left,sum_inner,
        Finset.sum_sub_distrib]
      rfl
    _ = ∑ i, ⟪nativeOddFluxReflection Q i,derivCoordCLM i Vbig⟫_ℝ := by
      simp only [hRow]
    _ = 0 := hPairQ

end WeightedCalderon.CriticalRegularity
