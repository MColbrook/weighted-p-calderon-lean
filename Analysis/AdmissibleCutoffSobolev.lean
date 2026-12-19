module

public import AdmissibleCutoffCoordinates
public import NativePositiveMatrixEnergy

/-! Actual localized cutoff gradient algebra without interior support.
The H10 product is genuine, and its actual H1 value is the cutoff product.
No boundary estimate is supplied as a premise. The matrix bound retains
actual native L2 cutoff-derivative products.
Proof reuse: native_norm_gradient_cutoff_sq_le by Codex AI,
with its pinned PDEAtlas cutoff calculus; Mathlib finite Hilbert tuple norms
and L-infinity/L2 multiplication. New admissible/localized interfaces:
Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

 theorem native_admissible_cutoff_gradient_sq_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM η T) :
    ‖wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω)‖^2 ≤
      2*∑ i : Fin n,‖(testFunctionLpTop (Ω := Ω) η •
        wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2 +
      2*∑ i : Fin n,‖(partialTestFunctionLpTop (Ω := Ω) η i •
        wkpBaseCoordinateCLM T : DerivLp n 2 Ω)‖^2 := by
  have hn : ‖wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω)‖^2=
      ∑ i : Fin n,‖derivCoordCLM i v‖^2 := Lp.norm_euclideanTuple_sq _
  rw [hn]
  have hterm (i : Fin n) : ‖derivCoordCLM i v‖^2 ≤
      2*‖(testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T :
        DerivLp n 2 Ω)‖^2 +
      2*‖(partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T :
        DerivLp n 2 Ω)‖^2 := by
    rw [native_admissible_cutoff_derivative η T v hv]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)
        (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)) 2
    nlinarith only [h,sq_nonneg
      (‖(testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖-
        ‖(partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T : DerivLp n 2 Ω)‖)]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) ↦ hterm i)

 theorem native_matrix_bilinear_le_coefficient_sum {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (Y : Fin n → DerivLp n 2 Ω) :
    nativeMatrixBilinear A Y Y ≤
      (∑ i : Fin n,∑ j : Fin n,‖A i j‖)*(∑ i : Fin n,‖Y i‖^2) := by
  classical
  let G : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω) := WithLp.toLp 2 Y
  have hYi (i : Fin n) : ‖Y i‖ ≤ ‖G‖ := PiLp.norm_apply_le G i
  have hGs : (∑ i : Fin n,‖Y i‖^2)=‖G‖^2 := (PiLp.norm_sq_eq_of_L2 _ G).symm
  have hterm (i j : Fin n) : inner ℝ (A i j • Y j) (Y i) ≤ ‖A i j‖*‖G‖^2 := by
    calc
      _ ≤ |inner ℝ (A i j • Y j) (Y i)| := le_abs_self _
      _ ≤ ‖A i j‖*‖Y j‖*‖Y i‖ := Lp.abs_inner_lpSMul_le _ _ _
      _ ≤ ‖A i j‖*‖G‖*‖G‖ := by gcongr <;> exact hYi _
      _ = _ := by ring
  rw [hGs]
  simpa only [nativeMatrixBilinear,multiplicationCoefficientOperator_apply,Finset.sum_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hterm i j))

end WeightedCalderon.CriticalRegularity
