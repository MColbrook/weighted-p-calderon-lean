module

public import NativeNormalStripEnergyBalance
public import NativePositiveMatrixEnergy

/-! True principal energy of the actual two-level native strip.
Its negative DN-versus-DT pairing equals the genuine multiplication-matrix
energy of eta*DT, with no symmetry assumption. Coercivity is used ONLY
on the attained strip in the true cutoff core; all other weak tail rows
vanish. Integrating real L2 representatives gives the actual norm-square
lower bound, without a global positive floor or matrix modification.
Codex AI; attributed native L2/matrix representative
and actual strip calculus. Numerical source constants are supplied later
by the already proved constitutive-relative source structure.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem native_strip_principal_pair_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : Fin n → Fin n → DerivLp n ∞ Ω)
    (N T : WkpSpaceOn n 1 2 Ω) (lo k : ℝ)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hDT : ∀ᵐ x ∂domainMeasure n Ω,η.toFun x ≠ 0 → ∀ l,
      wkpCoordinateCLM (singleDerivIndex n l) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex n l) N x else 0) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let q2 : DerivLp n ∞ Ω := testFunctionLpTop (squaredCutoff η);
    -(∑ i,⟪∑ j,multiplicationCoefficientOperator C i j
      (wkpCoordinateCLM (singleDerivIndex n j) N),
      q2 • wkpCoordinateCLM (singleDerivIndex n i) T⟫_ℝ)=
      nativeMatrixBilinear C
        (fun j => q • wkpCoordinateCLM (singleDerivIndex n j) T)
        (fun i => q • wkpCoordinateCLM (singleDerivIndex n i) T) := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let q2 : DerivLp n ∞ Ω := testFunctionLpTop (squaredCutoff η)
  let DT := fun i => wkpCoordinateCLM (singleDerivIndex n i) T
  let DN := fun i => wkpCoordinateCLM (singleDerivIndex n i) N
  have hp (i j : Fin n) :
      -⟪multiplicationCoefficientOperator C i j (DN j),q2 • DT i⟫_ℝ=
        ⟪multiplicationCoefficientOperator C i j (q • DT j),q • DT i⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hDT,testFunctionLpTop_apply_ae (Ω := Ω) η,
      testFunctionLpTop_apply_ae (Ω := Ω) (squaredCutoff η),
      multiplicationCoefficientOperator_apply_ae C i j (DN j),
      multiplicationCoefficientOperator_apply_ae C i j (q • DT j),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q2 (DT i),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (DT i),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (DT j)] with x hd hq hq2 ha hb hi2 hi hj
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hi2,hi,ha,hb,hj]
    simp only [Pi.smul_apply,smul_eq_mul]
    change -(q2 x*DT i x*(C i j x*DN j x))=
      (q x*DT i x)*(C i j x*(q x*DT j x))
    change q2 x=η.toFun x*η.toFun x at hq2
    change q x=η.toFun x at hq
    rw [hq,hq2]
    by_cases hz : η.toFun x=0
    · simp only [hz,zero_mul,mul_zero,neg_zero]
    · have hdi := hd hz i
      have hdj := hd hz j
      change DT i x=_ at hdi
      change DT j x=_ at hdj
      rw [hdi,hdj]
      split_ifs <;> ring
  dsimp only
  simp only [sum_inner,nativeMatrixBilinear,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hp i j

theorem native_strip_principal_coercivity {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : Fin n → Fin n → DerivLp n ∞ Ω)
    (N T : WkpSpaceOn n 1 2 Ω) (lo k α : ℝ)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hDT : ∀ᵐ x ∂domainMeasure n Ω,η.toFun x ≠ 0 → ∀ l,
      wkpCoordinateCLM (singleDerivIndex n l) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex n l) N x else 0)
    (hC : ∀ᵐ x ∂domainMeasure n Ω,η.toFun x ≠ 0 →
      lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
      ∀ ξ : Fin n → ℝ,α*(∑ i,(ξ i)^2) ≤ ∑ i,∑ j,C i j x*ξ j*ξ i) :
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let q2 : DerivLp n ∞ Ω := testFunctionLpTop (squaredCutoff η);
    α*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex n i) T‖^2) ≤
      -(∑ i,⟪∑ j,multiplicationCoefficientOperator C i j
        (wkpCoordinateCLM (singleDerivIndex n j) N),
        q2 • wkpCoordinateCLM (singleDerivIndex n i) T⟫_ℝ) := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let X := fun i => q • wkpCoordinateCLM (singleDerivIndex n i) T
  have hpoint : ∀ᵐ x ∂domainMeasure n Ω,
      α*(∑ i,(X i x)^2) ≤ ∑ i,∑ j,C i j x*X j x*X i x := by
    filter_upwards [hDT,hC,testFunctionLpTop_apply_ae (Ω := Ω) η,
      ae_all_iff.mpr (fun i : Fin n =>
        Lp.coeFn_lpSMul (r := (2 : ENNReal)) q
          (wkpCoordinateCLM (singleDerivIndex n i) T))] with x hd hc hq hm
    have hXi (i : Fin n) : X i x=η.toFun x*wkpCoordinateCLM (singleDerivIndex n i) T x := by
      have hh := hm i
      change X i x=q x*wkpCoordinateCLM (singleDerivIndex n i) T x at hh
      have hq' : q x=η.toFun x := hq
      exact hh.trans (by rw [hq'])
    by_cases hz : η.toFun x=0
    · simp only [hXi,hz,zero_mul,mul_zero,zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero]
      exact le_refl _
    · by_cases ha : lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k
      · exact hc hz ha (fun i => X i x)
      · have hx0 (i : Fin n) : X i x=0 := by rw [hXi i,hd hz i,if_neg ha,mul_zero]
        simp only [hx0,zero_mul,mul_zero,zero_pow (by norm_num : 2 ≠ 0),
          Finset.sum_const_zero]
        exact le_refl _
  have hInt (i : Fin n) : Integrable (fun x => (X i x)^2) (domainMeasure n Ω) := by
    have hh := (Lp.memLp (X i)).integrable_mul (Lp.memLp (X i))
    change Integrable (fun x => X i x*X i x) (domainMeasure n Ω) at hh
    simpa only [pow_two] using hh
  have hNorm (i : Fin n) : ‖X i‖^2=∫ x,(X i x)^2 ∂domainMeasure n Ω := by
    rw [← real_inner_self_eq_norm_sq (X i),L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial,pow_two]
  have hSum : α*(∑ i,‖X i‖^2)=∫ x,α*(∑ i,(X i x)^2) ∂domainMeasure n Ω := by
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hInt i)]
    simp only [hNorm]
  have hi := native_matrix_bilinear_integral C X X
  have hLower : α*(∑ i,‖X i‖^2) ≤ nativeMatrixBilinear C X X := by
    rw [hSum,hi.2]
    exact integral_mono_ae ((integrable_finsetSum _ (fun i _ => hInt i)).const_mul α) hi.1 hpoint
  dsimp only
  rw [native_strip_principal_pair_eq C N T lo k η hDT]
  exact hLower

end WeightedCalderon.CriticalRegularity
