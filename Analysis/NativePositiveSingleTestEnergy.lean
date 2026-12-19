module

public import NativePositiveMatrixEnergy
public import NativeSingleTestEnergy

/-!
# Genuine squared-cutoff energy for a positive native matrix

This uses the actual weak test eta^2 T and the actual L2 multiplication matrix.
Only positive semidefiniteness and symmetry are used on the whole domain.
There is no global ellipticity lower bound, and no claim that T solves every
weak test. In particular the interface applies to the actual negative-part
test equation after its restricted scalar load has been proved.

Proof reuse: the squared-cutoff product/inner-product calculation and load
bound are adapted from NativeSingleTestEnergy by Codex AI,
which attributes PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/Energy.lean.
The positive-matrix energy consequence is new work by Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem native_cutoff_matrix_energy_le_of_single_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient a) (hp : AEPositiveSemidefiniteCoefficient a)
    (f : DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ Ω)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
          ((tsupport_squaredCutoff_subset η).trans hη) T) =
      loadFunctional f
        (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
          ((tsupport_squaredCutoff_subset η).trans hη) T)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X : Fin n → DerivLp n 2 Ω :=
      fun i ↦ q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y : Fin n → DerivLp n 2 Ω :=
      fun i ↦ partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    nativeMatrixBilinear a X X ≤
      4 * nativeMatrixBilinear a Y Y +
        2 * ‖f‖ * ‖q‖^2 * ‖wkpBaseCoordinateCLM T‖ := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let t : DerivLp n 2 Ω := wkpBaseCoordinateCLM T
  let dt (i : Fin n) : DerivLp n 2 Ω :=
    wkpCoordinateCLM (singleDerivIndex n i) T
  let X : Fin n → DerivLp n 2 Ω := fun i ↦ q • dt i
  let Y : Fin n → DerivLp n 2 Ω := fun i ↦ d i • t
  let v : H¹₀(Ω) := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hv₀ : baseCoordCLM v = q • (q • t) := by
    rw [baseCoordCLM_cutoffH1ToH10]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • t = _
    rw [testFunctionLpTop_mul, lpSMul_top_top_two_assoc]
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • (q • dt i) + (q • (d i • t) + q • (d i • t)) := by
    rw [derivCoordCLM_cutoffH1ToH10, partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • dt i + _ = _
    simp only [testFunctionLpTop_mul, ← lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪a i j • dt j, derivCoordCLM i v⟫_ℝ =
      ⟪a i j • (q • dt j), q • dt i⟫_ℝ +
        2 * ⟪a i j • (q • dt j), d i • t⟫_ℝ := by
    rw [hvd, inner_add_right, inner_add_right]
    simp only [← Lp.inner_lpSMul_left q, lpSMul_top_top_two_comm q (a i j)]
    ring
  have hbalance : nativeMatrixBilinear a X X +
      2 * nativeMatrixBilinear a X Y = loadFunctional f v := by
    have hw : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v =
      loadFunctional f v := heq
    change (∑ i : Fin n, ∑ j : Fin n,
      ⟪a i j • dt j, derivCoordCLM i v⟫_ℝ) = _ at hw
    simp only [hpr, Finset.sum_add_distrib, ← Finset.mul_sum] at hw
    exact hw
  have hqbase : ‖baseCoordCLM v‖ ≤ ‖q‖^2 * ‖t‖ := by
    rw [hv₀, sq, mul_assoc]
    exact (Lp.norm_smul_le _ _).trans (by gcongr; exact Lp.norm_smul_le _ _)
  have hf : loadFunctional f v ≤ ‖f‖ * ‖q‖^2 * ‖t‖ := by
    rw [mul_assoc]
    exact (le_abs_self _).trans
      ((abs_real_inner_le_norm f (baseCoordCLM v)).trans (by gcongr))
  have he := native_matrix_bilinear_energy_le_of_single_equation
    a hs hp X Y (loadFunctional f v) hbalance
  change nativeMatrixBilinear a X X ≤
    4 * nativeMatrixBilinear a Y Y + 2 * ‖f‖ * ‖q‖^2 * ‖t‖
  linarith only [he, hf]


end WeightedCalderon.CriticalRegularity
