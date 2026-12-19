module
public import AdmissibleCutoffEnergy
public import AdmissibleDivergenceEnergy
/-! Actual admissible cutoff energy on arbitrary measurable native domains.
The earlier interfaces carried an unused C1ExtensionAtlas. The integral
algebra uses only actual L2 coordinate products, the genuine admissible
H10 test, and the literal test equation. Removing that unrelated geometry
permits the real halfspace application without pretending that an
unbounded halfspace has a finite bounded boundary atlas.
Proof reuse: AdmissibleCutoffEnergy/Rhs/DivergenceEnergy by Codex AI
Codex AI, native positive-matrix algebra by Codex AI,
and their attributed PDEAtlas Team Apache-2.0 native multiplication and
squared-cutoff identities, immutable 5667695a5658fd715b2b0066e961f33fe056b258.
The actual quantitative constants and proof bodies are retained.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem atlasFree_cutoff_gradient_sq_le_of_admissible_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} 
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

theorem atlasFree_cutoff_matrix_energy_le_of_admissible_rhs {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    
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

theorem atlasFree_cutoff_divergence_energy {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} 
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
  have he := atlasFree_cutoff_matrix_energy_le_of_admissible_rhs A hs hp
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

end WeightedCalderon.Extension
