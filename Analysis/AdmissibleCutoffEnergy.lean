module

public import AdmissibleCutoffCoordinates
public import NativePositiveMatrixEnergy
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-! Actual cutoff energy for any genuinely admissible H10 product.
The true product coordinate identities suffice; no interior support is
required. The eventual boundary application derives this admissibility
from the geometric trace and derives the single equation from the actual
weak PDE. This auxiliary theorem assumes that literal equation only.
Proof reuse: native_cutoff_gradient_sq_le_of_single_equation by Codex AI
Codex AI, itself attributed to PDEAtlas Team, Apache-2.0,
commit 5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/Energy.lean.
The localized positive-matrix energy algebra also reuses NativePositiveSingleTestEnergy by Codex AI and its attributed native calculus.
Boundary-admissible interface: Codex AI. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_cutoff_gradient_sq_le_of_admissible_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (a : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (ha : AEUniformlyElliptic a α)
    (f : DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM (squaredCutoff η) T)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=loadFunctional f v) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    α^2 * ∑ i : Fin n, ‖(q • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2 ≤
      4 * (∑ i : Fin n,∑ j : Fin n,‖a i j‖*‖partialTestFunctionLpTop (Ω := Ω) η i‖)^2 *
        ‖wkpBaseCoordinateCLM T‖^2 +
      2*α*‖q‖^2*‖f‖*‖wkpBaseCoordinateCLM T‖ := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let t : DerivLp n 2 Ω := wkpBaseCoordinateCLM T
  let dt (i : Fin n) : DerivLp n 2 Ω := wkpCoordinateCLM (singleDerivIndex n i) T
  let G : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω) :=
    WithLp.toLp 2 (fun i ↦ q • dt i)
  have hGi (i : Fin n) : ‖q • dt i‖ ≤ ‖G‖ := PiLp.norm_apply_le G i
  have hGs : ∑ i, ‖q • dt i‖ ^ 2 = ‖G‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ G).symm
  have hv₀ : baseCoordCLM v = q • (q • t) := by
    rw [native_admissible_cutoff_base (squaredCutoff η) T v hv]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • t = _
    rw [testFunctionLpTop_mul, lpSMul_top_top_two_assoc]
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • (q • dt i) + (q • (d i • t) + q • (d i • t)) := by
    rw [native_admissible_cutoff_derivative (squaredCutoff η) T v hv, partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • dt i + _ = _
    simp only [testFunctionLpTop_mul, ← lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪a i j • dt j, derivCoordCLM i v⟫_ℝ =
      ⟪a i j • (q • dt j), q • dt i⟫_ℝ +
        2 * ⟪a i j • (q • dt j), d i • t⟫_ℝ := by
    rw [hvd, inner_add_right, inner_add_right]
    simp only [← Lp.inner_lpSMul_left q, lpSMul_top_top_two_comm q (a i j)]
    ring
  have hcross (i j : Fin n) :
      |⟪a i j • (q • dt j), d i • t⟫_ℝ| ≤ ‖a i j‖ * ‖d i‖ * ‖G‖ * ‖t‖ := by
    calc
      _ ≤ ‖a i j‖ * ‖q • dt j‖ * ‖d i • t‖ := Lp.abs_inner_lpSMul_le _ _ _
      _ ≤ ‖a i j‖ * ‖G‖ * (‖d i‖ * ‖t‖) := by gcongr; exacts [hGi j, Lp.norm_smul_le _ _]
      _ = _ := by ring
  let M : ℝ := ∑ i, ∑ j, ‖a i j‖ * ‖d i‖
  have hprincipal : α * ‖G‖ ^ 2 - 2 * M * ‖G‖ * ‖t‖ ≤
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v := by
    have he := aeUniformlyElliptic_energy_le a ha (fun i ↦ q • dt i)
    simp only [real_inner_self_eq_norm_sq, multiplicationCoefficientOperator_apply,
      hGs] at he
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        (neg_le_abs _).trans (hcross i j)
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul] at hc
    change α * ‖G‖ ^ 2 - 2 * M * ‖G‖ * ‖t‖ ≤
      ∑ i, ∑ j, ⟪a i j • dt j, derivCoordCLM i v⟫_ℝ
    simp only [hpr, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [M] at *
    simp only [← Finset.sum_mul]
    linarith
  have hqbase : ‖baseCoordCLM v‖ ≤ ‖q‖ ^ 2 * ‖t‖ := by
    rw [hv₀, sq, mul_assoc]
    exact (Lp.norm_smul_le _ _).trans (by gcongr; exact Lp.norm_smul_le _ _)
  have hf : loadFunctional f v ≤ ‖f‖ * ‖q‖ ^ 2 * ‖t‖ := by
    rw [mul_assoc]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm f (baseCoordCLM v)).trans (by gcongr))
  have hweak : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v =
      loadFunctional f v := heq
  rw [hweak] at hprincipal
  have he : α * ‖G‖ ^ 2 ≤ 2 * M * ‖G‖ * ‖t‖ + ‖f‖ * ‖q‖ ^ 2 * ‖t‖ := by
    linarith
  change α ^ 2 * ∑ i, ‖q • dt i‖ ^ 2 ≤
    4 * M ^ 2 * ‖t‖ ^ 2 + 2 * α * ‖q‖ ^ 2 * ‖f‖ * ‖t‖
  rw [hGs]
  have hs := sq_nonneg (α * ‖G‖ - 2 * M * ‖t‖)
  have he' := mul_le_mul_of_nonneg_left he ha.1.le
  nlinarith only [hs, he']

theorem native_cutoff_matrix_energy_le_of_admissible_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient a) (hp : AEPositiveSemidefiniteCoefficient a)
    (f : DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM (squaredCutoff η) T)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=loadFunctional f v) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X : Fin n → DerivLp n 2 Ω :=
      fun i ↦ q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y : Fin n → DerivLp n 2 Ω :=
      fun i ↦ partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    nativeMatrixBilinear a X X ≤
      4 * nativeMatrixBilinear a Y Y +
        2 * loadFunctional f v := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let t : DerivLp n 2 Ω := wkpBaseCoordinateCLM T
  let dt (i : Fin n) : DerivLp n 2 Ω :=
    wkpCoordinateCLM (singleDerivIndex n i) T
  let X : Fin n → DerivLp n 2 Ω := fun i ↦ q • dt i
  let Y : Fin n → DerivLp n 2 Ω := fun i ↦ d i • t
  have hv₀ : baseCoordCLM v = q • (q • t) := by
    rw [native_admissible_cutoff_base (squaredCutoff η) T v hv]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • t = _
    rw [testFunctionLpTop_mul, lpSMul_top_top_two_assoc]
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • (q • dt i) + (q • (d i • t) + q • (d i • t)) := by
    rw [native_admissible_cutoff_derivative (squaredCutoff η) T v hv, partialSquaredCutoff_smul]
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
  exact native_matrix_bilinear_energy_le_of_single_equation a hs hp X Y (loadFunctional f v) hbalance

end WeightedCalderon.CriticalRegularity
