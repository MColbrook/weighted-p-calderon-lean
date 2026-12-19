module
public import ActualSecondOrderIntegralTaylor
public import ActualBilinearEuclideanCoordinateExpansion
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
/-! Literal coordinate coefficients for the second-order integral Taylor
remainder. The integrals contain the ACTUAL second Frechet derivative;
no quadratic factorization or coefficient certificate is supplied.
Codex AI, reusing the attributed integral Taylor theorem and
Mathlib Bochner integration of continuous bilinear maps. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
local notation "E" => EuclideanSpace ℝ (Fin n)

def actualIntegralQuadraticCoordinateCoefficient (f : E→F) (x z : E)
    (i j : Fin n) : F :=
  ∫ t in (0:ℝ)..1,(1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z)
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)

theorem actual_integral_quadratic_coordinate_factorization
    (f : E→F) (x z : E)
    (hf : ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 f (x+t • z)) :
    f (x+z)-f x-fderiv ℝ f x z=
      ∑ i : Fin n,∑ j : Fin n,(z i*z j) •
        actualIntegralQuadraticCoordinateCoefficient f x z i j := by
  have hD : ContinuousOn (fun t : ℝ => fderiv ℝ (fderiv ℝ f) (x+t • z))
      (Icc (0:ℝ) 1) := by
    intro t ht
    have hSecond : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (x+t • z) :=
      (((hf t ht).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have hPath : ContinuousAt (fun s : ℝ => x+s • z) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ => x+s • z)
      (g := fderiv ℝ (fderiv ℝ f)) (x := t) hSecond hPath).continuousWithinAt
  let G (i j : Fin n) (t : ℝ) : F :=
    (z i*z j) • ((1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
  have hG (i j : Fin n) : IntervalIntegrable (G i j) volume (0:ℝ) 1 := by
    have hc : ContinuousOn (G i j) (Icc (0:ℝ) 1) :=
      continuousOn_const.smul ((continuous_const.sub continuous_id).continuousOn.smul
        ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const))
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hPoint (t : ℝ) :
      (1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z) z z=
        ∑ i : Fin n,∑ j : Fin n,G i j t := by
    simpa only [G,ContinuousLinearMap.smul_apply] using!
      actual_bilinear_euclidean_coordinate_expansion
        ((1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z)) z
  rw [actual_second_order_integral_taylor f x z hf]
  calc
    _=∫ t in (0:ℝ)..1,∑ i : Fin n,∑ j : Fin n,G i j t := by
      congr 1
      funext t
      exact hPoint t
    _=∑ i : Fin n,∫ t in (0:ℝ)..1,∑ j : Fin n,G i j t := by
      apply intervalIntegral.integral_finsetSum
      intro i hi
      have hSumFun : (∑ j : Fin n,G i j)=(fun t => ∑ j : Fin n,G i j t) := by
        funext t
        simp only [Finset.sum_apply]
      rw [←hSumFun]
      exact IntervalIntegrable.sum Finset.univ (fun j _ => hG i j)
    _=∑ i : Fin n,∑ j : Fin n,∫ t in (0:ℝ)..1,G i j t := by
      apply Finset.sum_congr rfl
      intro i hi
      exact intervalIntegral.integral_finsetSum (fun j _ => hG i j)
    _=∑ i : Fin n,∑ j : Fin n,(z i*z j) •
        actualIntegralQuadraticCoordinateCoefficient f x z i j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact intervalIntegral.integral_smul (z i*z j) _

theorem actual_integral_quadratic_coordinate_coefficient_norm_le
    (f : E→F) (x z : E) (M : ℝ) (hM : 0≤M)
    (hSecond : ∀ t∈Icc (0:ℝ) 1,‖fderiv ℝ (fderiv ℝ f) (x+t • z)‖≤M)
    (i j : Fin n) :
    ‖actualIntegralQuadraticCoordinateCoefficient f x z i j‖≤M := by
  unfold actualIntegralQuadraticCoordinateCoefficient
  have hBound : ∀ t∈uIoc (0:ℝ) 1,
      ‖(1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z)
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)‖≤M := by
    intro t ht
    have ht' : t∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    have hEval : ‖fderiv ℝ (fderiv ℝ f) (x+t • z)
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)‖≤M := by
      calc
        _≤‖fderiv ℝ (fderiv ℝ f) (x+t • z)
              (EuclideanSpace.basisFun (Fin n) ℝ i)‖*
            ‖EuclideanSpace.basisFun (Fin n) ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
        _≤(‖fderiv ℝ (fderiv ℝ f) (x+t • z)‖*
              ‖EuclideanSpace.basisFun (Fin n) ℝ i‖)*
            ‖EuclideanSpace.basisFun (Fin n) ℝ j‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _=‖fderiv ℝ (fderiv ℝ f) (x+t • z)‖ := by simp
        _≤M := hSecond t ⟨ht'.1.le,ht'.2⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    exact (mul_le_mul_of_nonneg_right (by linarith [ht'.1] : 1-t≤1) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hEval)
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hBound

end WeightedCalderon
end
