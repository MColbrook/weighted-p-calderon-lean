module
public import InteriorVectorEquationTransport
public import NativeNegativeTesting
public import NativeCutoffEnergyBalance

/-! Actual compact negative-tail tests for vector divergence forcing.
The load is restricted only in the single actual cutoff equation. No lower-tail
PDE for arbitrary tests is asserted. The exact native squared-cutoff balance
is reused with a genuine vector right-hand side.
Attributed adaptation: InteriorPositiveVectorEnergy, NativeNegativeTesting and
NativeCutoffEnergyBalance, themselves reusing pinned PDEAtlas native calculus.
New proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem actual_vector_negative_part_single_equation
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ))
    (k : ℝ) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    ∃ G : Fin n → DerivLp n 2 Ω,
      (∀ j,(G j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => if wkpBaseCoordinateCLM u x < k then -(F j x) else 0) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A)
        (nativeLowerTruncation u k)
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
          ((tsupport_squaredCutoff_subset η).trans hη) (nativeLowerTruncation u k)) =
        -(∑ j,⟪G j,derivCoordCLM j
          (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
            ((tsupport_squaredCutoff_subset η).trans hη)
            (nativeLowerTruncation u k))⟫_ℝ) := by
  let w := wkpConstant k-u
  let G := fun j => interiorPositiveLoad w (-F j)
  let T := nativeLowerTruncation u k
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hw : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) w v =
        -(∑ j,⟪-F j,derivCoordCLM j v⟫_ℝ) := by
    have hh := actual_vector_divergence_affine_normalization A F u hEq (-1) k
    simpa only [neg_one_smul,neg_sub,w] using hh
  refine ⟨G,?_,?_⟩
  · intro j
    filter_upwards [interiorPositiveLoad_ae w (-F j),
      native_constant_sub_base_ae u k,Lp.coeFn_neg (F j)] with x hx hwx hFx
    change G j x=(if wkpBaseCoordinateCLM u x < k then -(F j x) else 0)
    change wkpBaseCoordinateCLM w x=k-wkpBaseCoordinateCLM u x at hwx
    simpa only [hwx,sub_pos,hFx,Pi.neg_apply] using hx
  · have hp : (∑ j,⟪-F j,derivCoordCLM j v⟫_ℝ) =
        ∑ j,⟪G j,derivCoordCLM j v⟫_ℝ :=
      Finset.sum_congr rfl fun j _ =>
        actual_interior_positive_cutoff_load_pairing w (-F j)
          (squaredCutoff η) v rfl j
    have hform := interiorVariableCoeffForm_posPart_cutoff A w (squaredCutoff η)
      ((tsupport_squaredCutoff_subset η).trans hη)
    change interiorVariableCoeffForm (multiplicationCoefficientOperator A) w v =
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v at hform
    exact hform.symm.trans ((hw v).trans (congrArg Neg.neg hp))

theorem actual_cutoff_vector_matrix_energy_balance
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω)
    (hEq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) T
      (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
        ((tsupport_squaredCutoff_subset η).trans hη) T) =
      -(∑ j,⟪F j,derivCoordCLM j
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
          ((tsupport_squaredCutoff_subset η).trans hη) T)⟫_ℝ)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i •
      wkpBaseCoordinateCLM T
    nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
      -(∑ j,⟪(q • F j : DerivLp n 2 Ω),X j⟫_ℝ)-
        2*(∑ j,⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ) := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i
  let t := wkpBaseCoordinateCLM T
  let dt := fun i : Fin n => wkpCoordinateCLM (singleDerivIndex n i) T
  let X := fun i : Fin n => q • dt i
  let Y := fun i : Fin n => d i • t
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • X i+(q • Y i+q • Y i) := by
    rw [derivCoordCLM_cutoffH1ToH10,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • dt i+_=_
    simp only [testFunctionLpTop_mul,←lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪A i j • dt j,derivCoordCLM i v⟫_ℝ =
      ⟪A i j • X j,X i⟫_ℝ+2*⟪A i j • X j,Y i⟫_ℝ := by
    rw [hvd,inner_add_right,inner_add_right]
    simp only [←Lp.inner_lpSMul_left q,lpSMul_top_top_two_comm q (A i j)]
    ring
  have hload (j : Fin n) : ⟪F j,derivCoordCLM j v⟫_ℝ =
      ⟪(q • F j : DerivLp n 2 Ω),X j⟫_ℝ+
        2*⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ := by
    rw [hvd]
    simp only [inner_add_right,←Lp.inner_lpSMul_left q]
    ring
  have hw : (∑ i : Fin n,∑ j : Fin n,⟪A i j • dt j,derivCoordCLM i v⟫_ℝ) =
      -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ) := hEq
  simp only [hpr,hload,Finset.sum_add_distrib,←Finset.mul_sum] at hw
  change nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
    -(∑ j,⟪(q • F j : DerivLp n 2 Ω),X j⟫_ℝ)-
      2*(∑ j,⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ)
  have hbalance : nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
      -((∑ j,⟪(q • F j : DerivLp n 2 Ω),X j⟫_ℝ)+
        2*(∑ j,⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ)) := hw
  exact hbalance.trans (by ring)

end WeightedCalderon.CriticalRegularity
