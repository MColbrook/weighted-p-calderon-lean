module

public import RawNormalizedTensorFamily

/-!
# The actual leading transformed tensor is the source diagonal model

The full-dimensional Frechet tensor is reduced to the already checked
planar transformation and the exact transverse identity. Every transverse
coordinate is retained; the n=0 case is the planar source dimension two.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

theorem waveFirst_ne_second (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro he
  have hv := congrArg Fin.val he
  norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv

theorem waveTriangular_first (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    waveTriangularCLM n u v x 0 = x 0 + u * x 1 := by
  simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, waveFirst_ne_second n, Ne.symm (waveFirst_ne_second n)]

theorem waveTriangular_second (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    waveTriangularCLM n u v x 1 = v * x 1 := by
  simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, waveFirst_ne_second n, Ne.symm (waveFirst_ne_second n)]
  <;> ring

theorem waveTriangular_transverse (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) : waveTriangularCLM n u v x i = x i := by
  simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hi0, hi1, Ne.symm hi0, Ne.symm hi1]

theorem waveTriangular_adjoint_formula (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (waveTriangularCLM n u v).adjoint x = x +
      (u * x 0 + (v - 1) * x 1) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1 := by
  classical
  have hinner (j : Fin (n + 2)) : ⟪x, EuclideanSpace.single j 1⟫_ℝ = x j := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  ext i
  rw [← EuclideanSpace.inner_basisFun_real (Fin (n + 2)) ((waveTriangularCLM n u v).adjoint x) i,
    ContinuousLinearMap.adjoint_inner_left]
  by_cases hi : i = 1 <;>
    simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply, hinner, hi, eq_comm]
    <;> ring

theorem waveTriangular_adjoint_first (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (waveTriangularCLM n u v).adjoint x 0 = x 0 := by
  rw [waveTriangular_adjoint_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, waveFirst_ne_second n]

theorem waveTriangular_adjoint_second (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (waveTriangularCLM n u v).adjoint x 1 = u * x 0 + v * x 1 := by
  rw [waveTriangular_adjoint_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  <;> ring

theorem waveTriangular_adjoint_transverse (n : ℕ) (u v : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin (n + 2)) (hi1 : i ≠ 1) : (waveTriangularCLM n u v).adjoint x i = x i := by
  rw [waveTriangular_adjoint_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hi1, Ne.symm hi1]

def leadingModelAction (n : ℕ) (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) := by
  classical
  exact WithLp.toLp 2 (fun i => if i = 0 ∨ i = 1 then v i else flattenTransverse p hp s * v i)

theorem leadingNormalizedTensor_eq_model (n : ℕ) (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    leadingNormalizedTensor n p hp s v = leadingModelAction n p hp s v := by
  classical
  let φ := deriv (flattenShift p hp) s
  let ψ := deriv (flattenPhase p hp) s
  let ρ := flattenDensity p hp s
  let r := phaseRadius p hp s ^ (2 - p)
  have hψ : ψ ≠ 0 := (flattenPhase_deriv_pos p hp s).ne'
  have hκ : kappa p ≠ 0 := (kappa_pos p hp).ne'
  have hcoef : r / kappa p * ρ = 1 := by
    have hpow : phaseRadius p hp s ^ (2 - p) * phaseRadius p hp s ^ (p - 2) = 1 := by
      rw [← Real.rpow_add (phaseRadius_pos p hp s)]
      convert Real.rpow_zero (phaseRadius p hp s) using 1
      congr 1
      ring
    change phaseRadius p hp s ^ (2 - p) / kappa p * flattenDensity p hp s = 1
    unfold flattenDensity
    calc
      _ = phaseRadius p hp s ^ (2 - p) * phaseRadius p hp s ^ (p - 2) := by field_simp [hκ] <;> ring
      _ = 1 := hpow
  have hvect := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Matrix.mulVec A ![v 0, v 1]) (flatten_plane_matrix p hp s)
  have hzero := congrFun hvect (0 : Fin 2)
  have hone := congrFun hvect (1 : Fin 2)
  simp [flattenJacobianMatrix, cellPlaneMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] at hzero hone
  have hrow0 : ψ⁻¹ * ((cellB11 p hp s * v 0 + cellB12 p hp s * (φ * v 0 + ψ * v 1)) +
      φ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1))) = ρ * v 0 := by
    dsimp only [φ, ψ, ρ]
    linear_combination hzero
  have hrow1 : ψ⁻¹ * (ψ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1))) = ρ * v 1 := by
    dsimp only [φ, ψ, ρ]
    linear_combination hone
  have htrans : r / (kappa p * ψ) * phaseRadius p hp s ^ (p - 2) = flattenTransverse p hp s := by
    calc
      _ = r / kappa p * (phaseRadius p hp s ^ (p - 2) / ψ) := by field_simp [hκ, hψ] <;> ring
      _ = r / kappa p * (ρ * flattenTransverse p hp s) := by rw [flatten_transverse_identity]
      _ = _ := by rw [← mul_assoc, hcoef, one_mul]
  ext i
  simp only [leadingNormalizedTensor, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.smul_apply, smul_eq_mul]
  by_cases hi0 : i = 0
  · subst i
    rw [waveTriangular_first, fluxDerivative_euclideanWave_first p hp 0 1 (waveFirst_ne_second n),
      fluxDerivative_euclideanWave_second p hp 0 1 (waveFirst_ne_second n),
      waveTriangular_adjoint_first, waveTriangular_adjoint_second]
    change r / (kappa p * ψ) * ((cellB11 p hp s * v 0 + cellB12 p hp s * (φ * v 0 + ψ * v 1)) +
      φ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1))) = _
    calc
      _ = r / kappa p * (ψ⁻¹ * ((cellB11 p hp s * v 0 + cellB12 p hp s * (φ * v 0 + ψ * v 1)) +
          φ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1)))) := by field_simp [hκ, hψ] <;> ring
      _ = r / kappa p * (ρ * v 0) := by rw [hrow0]
      _ = v 0 := by rw [← mul_assoc, hcoef, one_mul]
      _ = _ := by simp [leadingModelAction]
  · by_cases hi1 : i = 1
    · subst i
      rw [waveTriangular_second, fluxDerivative_euclideanWave_second p hp 0 1 (waveFirst_ne_second n),
        waveTriangular_adjoint_first, waveTriangular_adjoint_second]
      change r / (kappa p * ψ) * (ψ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1))) = _
      calc
        _ = r / kappa p * (ψ⁻¹ * (ψ * (cellB12 p hp s * v 0 + cellB22 p hp s * (φ * v 0 + ψ * v 1)))) := by field_simp [hκ, hψ] <;> ring
        _ = r / kappa p * (ρ * v 1) := by rw [hrow1]
        _ = v 1 := by rw [← mul_assoc, hcoef, one_mul]
        _ = _ := by simp [leadingModelAction]
    · rw [waveTriangular_transverse n _ _ _ i hi0 hi1,
        fluxDerivative_euclideanWave_transverse p hp 0 1 i (waveFirst_ne_second n) hi0 hi1,
        waveTriangular_adjoint_transverse n _ _ _ i hi1]
      change r / (kappa p * ψ) * (phaseRadius p hp s ^ (p - 2) * v i) = _
      rw [← mul_assoc, htrans]
      simp [leadingModelAction, hi0, hi1]

theorem flattenTransverse_inverse_eq_model (p : ℝ) (hp : 1 < p) (t : ℝ) :
    flattenTransverse p hp (flattenInverse p t) =
      Real.sin (kappa p * t) ^ 2 + (p - 1)⁻¹ * Real.cos (kappa p * t) ^ 2 := by
  unfold flattenTransverse
  rw [chi_flattenInverse]
  simp only [neg_mul, Real.sin_neg, Real.cos_neg, neg_sq]
  ring

end

end WeightedCalderon.Profile
