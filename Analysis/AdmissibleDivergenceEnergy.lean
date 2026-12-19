module

public import AdmissibleCutoffRhs

/-! True squared-cutoff energy for a one-coordinate divergence load.
The literal single-test equation is used, not a supplied energy bound.
Only the undifferentiated L2 load appears as eta*F; no bound for D_j F
is assumed. The coefficient is genuinely symmetric and uniformly elliptic.
Author: Codex AI. The squared-cutoff identities
are attributed to the accepted AdmissibleCutoffEnergy and PDEAtlas native
calculus (Apache-2.0, commit 5667695a5658fd715b2b0066e961f33fe056b258).
Positive-matrix Young algebra is reused from Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem native_cutoff_divergence_energy {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (hs : AESymmetricCoefficient A)
    (F : DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (j : Fin n) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM (squaredCutoff η) T)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
      -⟪F,derivCoordCLM j v⟫_ℝ) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X : Fin n → DerivLp n 2 Ω :=
      fun i ↦ q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y : Fin n → DerivLp n 2 Ω :=
      fun i ↦ partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    α^2*(∑ i,‖X i‖^2) ≤ 8*α*nativeMatrixBilinear A Y Y+
      12*‖(q • F : DerivLp n 2 Ω)‖^2+2*α^2*‖Y j‖^2 := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let X : Fin n → DerivLp n 2 Ω :=
    fun i ↦ q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y : Fin n → DerivLp n 2 Ω :=
    fun i ↦ partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
  let XP : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω) := WithLp.toLp 2 X
  let b := ‖(q • F : DerivLp n 2 Ω)‖
  let c := ‖Y j‖
  have hsum : ∑ i,‖X i‖^2=‖XP‖^2 := (PiLp.norm_sq_eq_of_L2 _ XP).symm
  have hXj : ‖X j‖≤‖XP‖ := PiLp.norm_apply_le XP j
  have hvd : derivCoordCLM j v=q • X j+(q • Y j+q • Y j) := by
    rw [native_admissible_cutoff_derivative (squaredCutoff η) T v hv,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) •
      wkpCoordinateCLM (singleDerivIndex n j) T+_= _
    simp only [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rfl
  have hload : -⟪F,derivCoordCLM j v⟫_ℝ ≤ b*‖XP‖+2*b*c := by
    have hx : -⟪(q • F : DerivLp n 2 Ω),X j⟫_ℝ≤b*‖XP‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hXj (norm_nonneg _)))
    have hy : -⟪(q • F : DerivLp n 2 Ω),Y j⟫_ℝ≤b*c :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rw [hvd]
    simp only [inner_add_right,← Lp.inner_lpSMul_left q]
    linarith
  have hp : AEPositiveSemidefiniteCoefficient A := by
    filter_upwards [hA.2] with x hx ξ
    exact (mul_nonneg hA.1.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))).trans (hx ξ)
  have he := native_cutoff_matrix_energy_le_of_admissible_rhs A hs hp
    (-⟪F,derivCoordCLM j v⟫_ℝ) T η v hv heq
  have hell := aeUniformlyElliptic_energy_le A hA X
  simp only [real_inner_self_eq_norm_sq] at hell
  change α*(∑ i,‖X i‖^2)≤nativeMatrixBilinear A X X at hell
  dsimp only at he
  have hcore : α*‖XP‖^2≤4*nativeMatrixBilinear A Y Y+2*b*‖XP‖+4*b*c := by
    rw [← hsum]
    change α*(∑ i,‖X i‖^2)≤_
    linarith only [hell,he,hload]
  have hα : 0<α := hA.1
  have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : 0≤2*α)
  have ha := sq_nonneg (α*‖XP‖-2*b)
  have hb := sq_nonneg (α*c-2*b)
  change α^2*(∑ i,‖X i‖^2)≤_
  rw [hsum]
  nlinarith only [hmul,ha,hb]

end WeightedCalderon.CriticalRegularity
