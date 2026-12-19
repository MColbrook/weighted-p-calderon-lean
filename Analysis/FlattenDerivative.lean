module

public import FlattenLipschitz

/-!
# The displayed flattening matrix is the actual Frechet Jacobian

This supplies the derivative bridge separately identified by the independent
AI Challenge review. The matrix transformation below therefore acts on the
Jacobian of the constructed map, not only on a matrix with plausible entries.
-/

@[expose] public section

namespace WeightedCalderon.Profile

noncomputable section

def flattenJacobianCLM (p : ℝ) (hp : 1 < p) (s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) +
    deriv (flattenShift p hp) s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (deriv (flattenPhase p hp) s • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_scaled_snd (f : ℝ → ℝ) (f' h : ℝ) (hh : h ≠ 0)
    (x : ℝ × ℝ) (hf : HasDerivAt f f' (x.2 / h)) :
    HasFDerivAt (fun y : ℝ × ℝ => h * f (y.2 / h))
      (f' • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have hdiv : HasFDerivAt (fun y : ℝ × ℝ => y.2 / h)
      (h⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have heq : (fun y : ℝ × ℝ => y.2 / h) =
        ⇑((h⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      funext y
      simp [div_eq_mul_inv, mul_comm]
    rw [heq]
    exact ((h⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  convert! (hf.comp_hasFDerivAt x hdiv).const_mul h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.snd, smul_eq_mul]
  field_simp [hh]

/-- Actual chain and product rules for the literal leading coordinate map. -/
theorem profileFlatten_hasFDerivAt (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (x : ℝ × ℝ) :
    HasFDerivAt (profileFlatten p hp h) (flattenJacobianCLM p hp (x.2 / h)) x := by
  have hφ := hasFDerivAt_scaled_snd (flattenShift p hp) _ h hh x
    (((flattenShift_contDiff p hp).differentiable (by simp) (x.2 / h)).hasDerivAt)
  have hψ := hasFDerivAt_scaled_snd (flattenPhase p hp) _ h hh x
    (((flattenPhase_contDiff p hp).differentiable (by simp) (x.2 / h)).hasDerivAt)
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add hφ).prodMk hψ

def pairDerivativeMatrix (f : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ f x (1, 0)).1, (fderiv ℝ f x (0, 1)).1;
     (fderiv ℝ f x (1, 0)).2, (fderiv ℝ f x (0, 1)).2]

theorem pairDerivativeMatrix_profileFlatten (p : ℝ) (hp : 1 < p)
    (h : ℝ) (hh : h ≠ 0) (x : ℝ × ℝ) :
    pairDerivativeMatrix (profileFlatten p hp h) x = flattenJacobianMatrix p hp (x.2 / h) := by
  unfold pairDerivativeMatrix
  rw [(profileFlatten_hasFDerivAt p hp h hh x).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flattenJacobianCLM, flattenJacobianMatrix]

/-- The source matrix transformation with the Jacobian formed directly
from the actual Frechet derivative of the actual coordinate map. -/
theorem actual_flatten_plane_matrix (p : ℝ) (hp : 1 < p)
    (h : ℝ) (hh : h ≠ 0) (x : ℝ × ℝ) :
    (deriv (flattenPhase p hp) (x.2 / h))⁻¹ •
      (pairDerivativeMatrix (profileFlatten p hp h) x * cellPlaneMatrix p hp (x.2 / h) *
        (pairDerivativeMatrix (profileFlatten p hp h) x).transpose) =
      flattenDensity p hp (x.2 / h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pairDerivativeMatrix_profileFlatten p hp h hh x]
  exact flatten_plane_matrix p hp (x.2 / h)

end

end WeightedCalderon.Profile
