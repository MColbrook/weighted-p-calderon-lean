module
public import AtlasFreeCutoffEnergy

/-! True squared-cutoff energy with an actual vector L2 divergence load.
The literal single-test equation is used. The full row tuple of eta*F is
paired in the genuine finite Hilbert product, so Cauchy-Schwarz controls
ALL load components together without a coordinate-count loss or a bound
on any derivative of F. Real Young algebra yields the explicit 8/12/2
constants. No boundary atlas or supplied energy estimate is assumed.
Reuse: attributed native squared-cutoff/form identities, root-authored
positive-matrix energy, and Mathlib finite Hilbert product calculus;
proof extends the author's accepted one-coordinate atlas-free estimate.
New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem atlasFree_cutoff_vector_divergence_energy {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (hs : AESymmetricCoefficient A)
    (F : Fin n → DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (v : H10SpaceOn n Ω)
    (hv : v.val=cutoffCLM (squaredCutoff η) T)
    (heq : interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
      -(∑ j,⟪F j,derivCoordCLM j v⟫)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*nativeMatrixBilinear A Y Y+
      12*(∑ j,‖(q • F j : DerivLp n 2 Ω)‖^2)+2*α^2*(∑ j,‖Y j‖^2) := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
  let XP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 X
  let YP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 Y
  let Z : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 (fun j => q • F j)
  let b := ‖Z‖
  let c := ‖YP‖
  have hsum : ∑ i,‖X i‖^2=‖XP‖^2 := (PiLp.norm_sq_eq_of_L2 _ XP).symm
  have hsumY : ∑ i,‖Y i‖^2=‖YP‖^2 := (PiLp.norm_sq_eq_of_L2 _ YP).symm
  have hsumZ : ∑ j,‖(q • F j : DerivLp n 2 Ω)‖^2=‖Z‖^2 := (PiLp.norm_sq_eq_of_L2 _ Z).symm
  have hinnerX : ∑ j,⟪(q • F j : DerivLp n 2 Ω),X j⟫=⟪Z,XP⟫ := by
    rw [PiLp.inner_apply]
  have hinnerY : ∑ j,⟪(q • F j : DerivLp n 2 Ω),Y j⟫=⟪Z,YP⟫ := by
    rw [PiLp.inner_apply]
  have hvd (j : Fin n) : derivCoordCLM j v=q • X j+(q • Y j+q • Y j) := by
    rw [native_admissible_cutoff_derivative (squaredCutoff η) T v hv,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) •
      wkpCoordinateCLM (singleDerivIndex n j) T+_=_
    simp only [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rfl
  have hload : -(∑ j,⟪F j,derivCoordCLM j v⟫) ≤ b*‖XP‖+2*b*c := by
    have hx : -⟪Z,XP⟫ ≤ b*‖XP‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hy : -⟪Z,YP⟫ ≤ b*c := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hi (j : Fin n) : ⟪F j,derivCoordCLM j v⟫=
        ⟪(q • F j : DerivLp n 2 Ω),X j⟫+
          (⟪(q • F j : DerivLp n 2 Ω),Y j⟫+⟪(q • F j : DerivLp n 2 Ω),Y j⟫) := by
      rw [hvd]
      simp only [inner_add_right,← Lp.inner_lpSMul_left q]
    simp_rw [hi]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hinnerX,hinnerY]
    linarith
  have hp : AEPositiveSemidefiniteCoefficient A := by
    filter_upwards [hA.2] with x hx ξ
    exact (mul_nonneg hA.1.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i))).trans (hx ξ)
  have he := atlasFree_cutoff_matrix_energy_le_of_admissible_rhs A hs hp
    (-(∑ j,⟪F j,derivCoordCLM j v⟫)) T η v hv heq
  have hell := aeUniformlyElliptic_energy_le A hA X
  simp only [real_inner_self_eq_norm_sq] at hell
  change α*(∑ i,‖X i‖^2)≤nativeMatrixBilinear A X X at hell
  dsimp only at he
  have hcore : α*‖XP‖^2≤4*nativeMatrixBilinear A Y Y+2*b*‖XP‖+4*b*c := by
    rw [← hsum]
    change α*(∑ i,‖X i‖^2)≤_
    linarith only [hell,he,hload]
  have hα : 0 < α := hA.1
  have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ 2*α)
  have ha := sq_nonneg (α*‖XP‖-2*b)
  have hb := sq_nonneg (α*c-2*b)
  change α^2*(∑ i,‖X i‖^2)≤_
  rw [hsum,hsumZ,hsumY]
  nlinarith only [hmul,ha,hb]

end WeightedCalderon.Extension
