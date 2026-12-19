module
public import NativeL2Linearization
public import PDE.Elliptic.Regularity.Boundary.H2.TangentialDifferenceQuotient
/-! True zero-trace tangential derivative and constructed linear equation.
The actual H2 zero trace gives an actual H10 tangential derivative by
pinned PDEAtlas difference quotients and closedness. An actual H1 flux with
its original scalar L2 weak source constructs a genuine divergence-load
linear equation, including the exact source sign. Coefficients may be any
actual bounded native matrix; the displayed forcing retains the literal
flux derivative, allowing later local constitutive identification.
No differentiated PDE or forcing graph is assumed. Codex AI assembly;
PDEAtlas Team Apache-2.0 and attributed native L2 differentiation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_actual_native_tangential_H2_derivative_H10 {n : ℕ} [Fact (0 < n)]
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n))
    (k : Fin n) (hk : k ≠ PDE.Common.lastIndex (n := n)) :
    ∃ T : Wkp0SpaceOn n 1 2 (HalfSpace.upper n),
      (T : WkpSpaceOn n 1 2 (HalfSpace.upper n)) = partialDerivCLM k W := by
  have ht : partialDerivCLM k W ∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n) := by
    exact tangentialDerivative_mem_H10 W hTrace k hk
  exact ⟨⟨partialDerivCLM k W,ht⟩,rfl⟩

theorem exists_actual_native_linearized_H10_equation_from_H1_flux {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (hQ : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ) = ⟪f,baseCoordCLM v⟫_ℝ)
    (k : Fin n) (T : Wkp0SpaceOn n 1 2 Ω)
    (a : Fin n → Fin n → DerivLp n ∞ Ω) :
    ∃ F : Fin n → DerivLp n 2 Ω,
      (∀ i,F i =
        (∑ j,multiplicationCoefficientOperator a i j (derivCoordCLM j T)) -
          wkpCoordinateCLM (singleDerivIndex n k) (Q i) - (if i = k then f else 0)) ∧
      ∀ v : Wkp0SpaceOn n 1 2 Ω,
        variableCoeffForm (multiplicationCoefficientOperator a) T v =
          ∑ i,⟪F i,derivCoordCLM i v⟫_ℝ := by
  classical
  let S (i : Fin n) : DerivLp n 2 Ω :=
    ∑ j,multiplicationCoefficientOperator a i j (derivCoordCLM j T)
  let D (i : Fin n) : DerivLp n 2 Ω := if i = k then f else 0
  let F (i : Fin n) : DerivLp n 2 Ω :=
    S i-wkpCoordinateCLM (singleDerivIndex n k) (Q i)-D i
  refine ⟨F,(fun _ => rfl),?_⟩
  intro v
  have hDelta : (∑ i,⟪D i,derivCoordCLM i v⟫_ℝ) = ⟪f,derivCoordCLM k v⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp only [D,if_pos rfl]
    · intro i _ hik
      simp only [D,if_neg hik,inner_zero_left]
    · simp
  have hForm : variableCoeffForm (multiplicationCoefficientOperator a) T v =
      ∑ i,⟪S i,derivCoordCLM i v⟫_ℝ := by
    simp only [variableCoeffForm_apply,S,sum_inner]
  have hDiff := Extension.native_H1_L2_weak_pairing_differentiated Q f hQ k v
  rw [hForm]
  simp only [F,inner_sub_left,Finset.sum_sub_distrib]
  rw [hDelta]
  linarith

end WeightedCalderon.CriticalRegularity
