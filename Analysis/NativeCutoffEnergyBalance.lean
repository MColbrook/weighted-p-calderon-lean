module

public import NativePositiveSingleTestEnergy

/-!
# Exact squared-cutoff matrix energy balance before any estimate

The literal compact H10 test eta^2*T has its genuine native Leibniz
coordinates. Its true coefficient pairing splits exactly into the
cutoff principal energy and twice the cutoff cross term. No symmetry,
positivity or coefficient-norm bound is needed for this identity.
Proof reuse: the exact hpr/hbalance portion of NativePositiveSingleTestEnergy
by Codex AI, retaining its attribution to NativeSingleTestEnergy
and PDEAtlas Apache2.0 DeGiorgi/Energy at the pinned commit.
This explicit public identity adapter is by Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_cutoff_matrix_energy_balance_of_single_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T
      (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη) T)=
      loadFunctional f
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη) T)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X (i : Fin n) : DerivLp n 2 Ω := q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y (i : Fin n) : DerivLp n 2 Ω := partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    nativeMatrixBilinear a X X+2*nativeMatrixBilinear a X Y=
      loadFunctional f
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη) T) := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop (Ω := Ω) η i
  let t : DerivLp n 2 Ω := wkpBaseCoordinateCLM T
  let dt (i : Fin n) : DerivLp n 2 Ω := wkpCoordinateCLM (singleDerivIndex n i) T
  let v : H¹₀(Ω) := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hvd (i : Fin n) : derivCoordCLM i v=
      q • (q • dt i)+(q • (d i • t)+q • (d i • t)) := by
    rw [derivCoordCLM_cutoffH1ToH10,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • dt i+_= _
    simp only [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪a i j • dt j,derivCoordCLM i v⟫_ℝ=
      ⟪a i j • (q • dt j),q • dt i⟫_ℝ+2*⟪a i j • (q • dt j),d i • t⟫_ℝ := by
    rw [hvd,inner_add_right,inner_add_right]
    simp only [← Lp.inner_lpSMul_left q,lpSMul_top_top_two_comm q (a i j)]
    ring
  have hw : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=loadFunctional f v := heq
  change (∑ i : Fin n,∑ j : Fin n,⟪a i j • dt j,derivCoordCLM i v⟫_ℝ)=_ at hw
  simp only [hpr,Finset.sum_add_distrib,← Finset.mul_sum] at hw
  exact hw


end WeightedCalderon.CriticalRegularity
