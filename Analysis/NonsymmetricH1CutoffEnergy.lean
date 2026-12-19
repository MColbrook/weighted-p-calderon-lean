module
public import VectorDivergenceCutoffEnergy

/-! True squared-cutoff energy for nonsymmetric coercive matrices and
native H1 tests. No zero trace or matrix symmetry is needed: the only
PDE premise is the displayed genuine one-test balance. The cross term
is bounded by the actual entry norms, with the larger square budget.
Reuse: native cutoff weak Leibniz rows (PDEAtlas Apache-2.0) and the
finite Hilbert load argument from VectorDivergenceCutoffEnergy, both
attributed in the imports. New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem native_H1_cutoff_derivative {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM ρ T) =
      testFunctionLpTop (Ω := Ω) ρ • wkpCoordinateCLM (singleDerivIndex n i) T +
      partialTestFunctionLpTop (Ω := Ω) ρ i • wkpBaseCoordinateCLM T := by
  apply Lp.ext
  have hleft := cutoffCLM_singleDeriv_apply_ae (n := n) (p := 2) (Ω := Ω) ρ T i
  have hρ := testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ
  have hdρ := partialTestFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ i
  have hmulρ := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (testFunctionLpTop (n := n) (Ω := Ω) ρ) (wkpCoordinateCLM (singleDerivIndex n i) T)
  have hmuldρ := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i) (wkpBaseCoordinateCLM T)
  have hadd := Lp.coeFn_add
    (testFunctionLpTop (n := n) (Ω := Ω) ρ • wkpCoordinateCLM (singleDerivIndex n i) T)
    (partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i • wkpBaseCoordinateCLM T)
  filter_upwards [hleft,hρ,hdρ,hmulρ,hmuldρ,hadd] with x hl hρx hdρx hmρ hmdρ ha
  change ((((cutoffCLM ρ T : WkpSpaceOn n 1 2 Ω) :
    WkpAmbientOn n 1 2 Ω) (singleDerivIndex n i) : DerivLp n 2 Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hl,ha]
  simp only [Pi.add_apply]
  rw [hmρ,hmdρ]
  simp only [smul_eq_mul,Pi.mul_apply]
  rw [hρx,hdρx]
  rfl

 theorem native_matrix_bilinear_abs_le_entry_norm_sum
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (X Y : Fin n → DerivLp n 2 Ω) :
    |nativeMatrixBilinear A X Y| ≤
      (∑ i : Fin n,∑ j : Fin n,‖A i j‖)*
        ‖(WithLp.toLp 2 X : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω))‖*
        ‖(WithLp.toLp 2 Y : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω))‖ := by
  classical
  let XP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 X
  let YP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 Y
  have ht (i j : Fin n) : |⟪A i j • X j,Y i⟫_ℝ| ≤ ‖A i j‖*‖XP‖*‖YP‖ := by
    apply (Lp.abs_inner_lpSMul_le _ _ _).trans
    gcongr
    · exact PiLp.norm_apply_le XP j
    · exact PiLp.norm_apply_le YP i
  change |∑ i : Fin n,∑ j : Fin n,⟪A i j • X j,Y i⟫_ℝ| ≤ _
  calc
    _ ≤ ∑ i : Fin n,∑ j : Fin n,|⟪A i j • X j,Y i⟫_ℝ| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n,∑ j : Fin n,‖A i j‖*‖XP‖*‖YP‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by
      simp only [← Finset.sum_mul]
      rfl

 theorem native_nonsymmetric_H1_cutoff_vector_energy {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (F : Fin n → DerivLp n 2 Ω) (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hEq : nativeMatrixBilinear A
      (fun j => wkpCoordinateCLM (singleDerivIndex n j) T)
      (fun i => wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM (squaredCutoff η) T)) =
      -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex n j) (cutoffCLM (squaredCutoff η) T)⟫_ℝ)) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
    let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤
      (8*(∑ i : Fin n,∑ j : Fin n,‖A i j‖)^2+2*α^2)*(∑ i,‖Y i‖^2)+
        4*(∑ j,‖(q • F j : DerivLp n 2 Ω)‖^2) := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let X := fun i : Fin n => q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y := fun i : Fin n => partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
  let XP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 X
  let YP : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 Y
  let Z : PiLp 2 (fun _ : Fin n => DerivLp n 2 Ω) := WithLp.toLp 2 (fun j => q • F j)
  let M := ∑ i : Fin n,∑ j : Fin n,‖A i j‖
  have hsum : ∑ i,‖X i‖^2=‖XP‖^2 := (PiLp.norm_sq_eq_of_L2 _ XP).symm
  have hsumY : ∑ i,‖Y i‖^2=‖YP‖^2 := (PiLp.norm_sq_eq_of_L2 _ YP).symm
  have hsumZ : ∑ j,‖(q • F j : DerivLp n 2 Ω)‖^2=‖Z‖^2 := (PiLp.norm_sq_eq_of_L2 _ Z).symm
  have hvd (i : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM (squaredCutoff η) T) =
        q • X i+(q • Y i+q • Y i) := by
    rw [native_H1_cutoff_derivative,partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) •
      wkpCoordinateCLM (singleDerivIndex n i) T+_=_
    simp only [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) :
      ⟪A i j • wkpCoordinateCLM (singleDerivIndex n j) T,
        wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM (squaredCutoff η) T)⟫_ℝ =
      ⟪A i j • X j,X i⟫_ℝ+2*⟪A i j • X j,Y i⟫_ℝ := by
    rw [hvd]
    simp only [inner_add_right,← Lp.inner_lpSMul_left q,lpSMul_top_top_two_comm q (A i j)]
    ring
  have hbalance : nativeMatrixBilinear A X X+2*nativeMatrixBilinear A X Y =
      -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex n j) (cutoffCLM (squaredCutoff η) T)⟫_ℝ) := by
    simpa only [nativeMatrixBilinear,multiplicationCoefficientOperator_apply,hpr,
      Finset.sum_add_distrib,← Finset.mul_sum] using hEq
  have hload : -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex n j)
      (cutoffCLM (squaredCutoff η) T)⟫_ℝ) ≤ ‖Z‖*‖XP‖+2*‖Z‖*‖YP‖ := by
    have hx : -⟪Z,XP⟫_ℝ ≤ ‖Z‖*‖XP‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hy : -⟪Z,YP⟫_ℝ ≤ ‖Z‖*‖YP‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hi (j : Fin n) : ⟪F j,wkpCoordinateCLM (singleDerivIndex n j)
        (cutoffCLM (squaredCutoff η) T)⟫_ℝ =
        ⟪(q • F j : DerivLp n 2 Ω),X j⟫_ℝ+
          (⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ+⟪(q • F j : DerivLp n 2 Ω),Y j⟫_ℝ) := by
      rw [hvd]
      simp only [inner_add_right,← Lp.inner_lpSMul_left q]
    simp_rw [hi]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    change -(⟪Z,XP⟫_ℝ+(⟪Z,YP⟫_ℝ+⟪Z,YP⟫_ℝ)) ≤ _
    linarith
  have hell := aeUniformlyElliptic_energy_le A hA X
  simp only [real_inner_self_eq_norm_sq] at hell
  change α*(∑ i,‖X i‖^2)≤nativeMatrixBilinear A X X at hell
  rw [hsum] at hell
  have hcross := native_matrix_bilinear_abs_le_entry_norm_sum A X Y
  change |nativeMatrixBilinear A X Y| ≤ M*‖XP‖*‖YP‖ at hcross
  have hlo := neg_le_abs (nativeMatrixBilinear A X Y)
  have he : α*‖XP‖^2 ≤ 2*M*‖XP‖*‖YP‖+‖Z‖*‖XP‖+2*‖Z‖*‖YP‖ := by
    linarith only [hell,hcross,hlo,hbalance,hload]
  have hm := mul_le_mul_of_nonneg_left he hA.1.le
  have h1 := sq_nonneg (α*‖XP‖-(2*M*‖YP‖+‖Z‖))
  have h2 := sq_nonneg (2*M*‖YP‖-‖Z‖)
  have h3 := sq_nonneg (α*‖YP‖-‖Z‖)
  change α^2*(∑ i,‖X i‖^2) ≤ _
  rw [hsum,hsumY,hsumZ]
  nlinarith only [hm,h1,h2,h3]

end WeightedCalderon.Extension
