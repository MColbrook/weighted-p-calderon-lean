module

public import NativePositiveMatrixEnergy
public import NativeNormalReferenceFields

/-! Literal normalization of the arbitrary-H1 normal law and its relative load.
Actual graph/L2 scalar multiplication preserves the true all-H1 equation.
The radius/amplitude inequalities cancel the small amplitude in the
displayed geometry load; one outside budget is independent of amplitude,
radius and constitutive scale. No normalized equation, forcing estimate
or trace certificate is assumed. Reuse attributed genuine native CLMs,
matrix pairing and Mathlib real inner-product algebra.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem native_matrix_bilinear_smul_first {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y : Fin n → DerivLp n 2 Ω) (t : ℝ) :
    nativeMatrixBilinear A (fun j => t • X j) Y=t*nativeMatrixBilinear A X Y := by
  classical
  simp only [nativeMatrixBilinear,map_smul,real_inner_smul_left,Finset.mul_sum]

theorem native_all_H1_vector_equation_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (U : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ V : WkpSpaceOn n 1 2 Ω,
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex n j) U)
        (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)=
          -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex n j) V⟫_ℝ))
    (t : ℝ) :
    ∀ V : WkpSpaceOn n 1 2 Ω,
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex n j) (t • U))
        (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)=
          -(∑ j,⟪t • F j,wkpCoordinateCLM (singleDerivIndex n j) V⟫_ℝ) := by
  intro V
  simp only [map_smul,native_matrix_bilinear_smul_first,hEq V,
    real_inner_smul_left,← Finset.mul_sum,mul_neg]

theorem signed_relative_normal_load_bound {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ R K C σ s : ℝ) (hμ : 0<μ) (hR : 0<R) (hR1 : R≤1) (hRμ : R≤μ)
    (hK : 0≤K) (hC : 0≤C) (hσ : 0≤σ) (hs : |s|≤1)
    (f : G) (hf : ‖f‖≤C*σ*(K*μ+1)) :
    ‖(s/μ) • f‖≤(C*(K+1)/R)*σ := by
  have ht : |s/μ|≤1/μ := by
    rw [abs_div,abs_of_pos hμ]
    exact div_le_div_of_nonneg_right hs hμ.le
  have hbudget : R*(K*μ+1)≤μ*(K+1) := by
    have hh := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hK hμ.le)
    nlinarith only [hh,hRμ]
  have hdiv : (K*μ+1)/μ≤(K+1)/R :=
    (div_le_div_iff₀ hμ hR).2 (by nlinarith only [hbudget])
  calc
    _ = |s/μ| *‖f‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ (1/μ)*(C*σ*(K*μ+1)) :=
      mul_le_mul ht hf (norm_nonneg _) (by positivity)
    _ = (C*σ)*((K*μ+1)/μ) := by ring
    _ ≤ (C*σ)*((K+1)/R) := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC hσ)
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
