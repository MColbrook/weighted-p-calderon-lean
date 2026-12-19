module

public import AdmissibleCutoffEnergy

/-! A true admissible squared-cutoff identity with an arbitrary real load.
This generalizes the proved scalar-load interface without assuming a norm
estimate or any PDE for a zero extension. It is instantiated below with the
literal divergence-load pairing. Proof adaptation: Codex AI
Codex AI, from the separately reviewed AdmissibleCutoffEnergy
by the same AI author; its native positive-matrix algebra is by Codex AI
Codex AI and uses attributed PDEAtlas calculus, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem native_cutoff_matrix_energy_le_of_admissible_rhs {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient a) (hp : AEPositiveSemidefiniteCoefficient a)
    (P : ℝ) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM (squaredCutoff η) T)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=P) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X : Fin n → DerivLp n 2 Ω :=
      fun i ↦ q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y : Fin n → DerivLp n 2 Ω :=
      fun i ↦ partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    nativeMatrixBilinear a X X ≤
      4 * nativeMatrixBilinear a Y Y +
        2 * P := by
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
      2 * nativeMatrixBilinear a X Y = P := by
    have hw : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v =
      P := heq
    change (∑ i : Fin n, ∑ j : Fin n,
      ⟪a i j • dt j, derivCoordCLM i v⟫_ℝ) = _ at hw
    simp only [hpr, Finset.sum_add_distrib, ← Finset.mul_sum] at hw
    exact hw
  exact native_matrix_bilinear_energy_le_of_single_equation a hs hp X Y (P) hbalance


end WeightedCalderon.CriticalRegularity
