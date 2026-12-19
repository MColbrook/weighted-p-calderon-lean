module

public import CoordinatePiola
public import CorrectedJacobianFamily

/-!
# Exact actual Jacobian determinants

The full Euclidean triangular derivative is the identity with one column
replaced. Mathlib's alternating determinant formula proves its determinant
is exactly psi'. Consequently the source j=psi' det(DG) identity holds
for the actual corrected Frechet Jacobian in every dimension.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

def waveTriangularColumn (n : ℕ) (u v : ℝ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then u else if i = 1 then v else 0

theorem coordinateMatrix_waveTriangularCLM (n : ℕ) (u v : ℝ) :
    CalderonN.coordinateMatrix (waveTriangularCLM n u v) =
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol 1 (waveTriangularColumn n u v) := by
  classical
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  have hcolumn (i : Fin (n + 2)) :
      waveTriangularCLM n u v (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1) i = waveTriangularColumn n u v i := by
    by_cases hi0 : i = 0
    · subst i
      simp [waveTriangularCLM, waveTriangularColumn, ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, h01, Ne.symm h01]
    · by_cases hi1 : i = 1
      · subst i
        simp [waveTriangularCLM, waveTriangularColumn, ContinuousLinearMap.smulRight_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, h01, Ne.symm h01]
        <;> ring
      · simp [waveTriangularCLM, waveTriangularColumn, ContinuousLinearMap.smulRight_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
          hi0, hi1, Ne.symm hi0, Ne.symm hi1]
  ext i j
  rw [CalderonN.coordinateMatrix_apply, calderon_axis_eq_basis]
  by_cases hj : j = 1
  · subst j
    simpa only [Matrix.updateCol_self] using hcolumn i
  · have hb : EuclideanSpace.basisFun (Fin (n + 2)) ℝ j 1 = 0 := by
      simp [EuclideanSpace.basisFun_apply, hj, Ne.symm hj]
    simp [waveTriangularCLM, Matrix.updateCol_apply, hj, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb, EuclideanSpace.basisFun_apply, Matrix.one_apply, eq_comm]

theorem waveTriangularCLM_det (n : ℕ) (u v : ℝ) : (waveTriangularCLM n u v).det = v := by
  classical
  let c := waveTriangularColumn n u v
  have hsum : (fun k : Fin (n + 2) => ∑ i : Fin (n + 2), c i • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) k i) = c := by
    funext k
    simp [Matrix.one_apply, smul_eq_mul]
  have hdet := Matrix.det_updateCol_sum (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (1 : Fin (n + 2)) c
  rw [hsum] at hdet
  change LinearMap.det (waveTriangularCLM n u v).toLinearMap = v
  rw [← CalderonN.coordinateMatrix_det_eq, coordinateMatrix_waveTriangularCLM]
  have hcol : ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol 1 c).det = c 1 := by
    simpa only [Matrix.det_one, smul_eq_mul, mul_one] using hdet
  change ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol 1 c).det = v
  rw [hcol]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  simp [c, waveTriangularColumn, h10]

theorem correctedJacobianFamily_det_factor (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) :
    (correctedJacobianFamily n p hp ell theta z).det = deriv (flattenPhase p hp) z.1.2 *
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 2))) +
        z.2 • Parametric.partialFirst (slowCorrectionFamily 0 1 ell theta) (z.1.1, z.2)).det := by
  unfold correctedJacobianFamily
  rw [show ∀ A B : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)),
      (A.comp B).det = A.det * B.det from fun A B => LinearMap.det_comp A.toLinearMap B.toLinearMap]
  rw [waveTriangularCLM_det]

theorem correctedJacobianFamily_det_pos (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : |h| < C.radius)
    (x : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
    0 < (correctedJacobianFamily n p hp ell theta ((x, s), h)).det := by
  have hDG := (correctedSlowMap_hasFDerivAt h 0 1 ell theta C.ell_smooth C.theta_smooth x).fderiv
  rw [correctedJacobianFamily_det_factor, ← hDG]
  exact mul_pos (flattenPhase_deriv_pos p hp s) (C.correctedSlowMap_det_pos h hh x)

theorem correctedJacobianFamily_zero (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
    correctedJacobianFamily n p hp ell theta ((x, s), 0) =
      waveTriangularCLM n (deriv (flattenShift p hp) s) (deriv (flattenPhase p hp) s) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [correctedJacobianFamily, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]

end

end WeightedCalderon.Profile
