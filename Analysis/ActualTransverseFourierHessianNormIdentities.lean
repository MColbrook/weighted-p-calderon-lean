module
public import ActualTransverseFourierScaledSecondTests
public import ActualComplexCompactTestIntegralNorm
/-! Exact finite Hessian-block Fourier norm identities. The full transverse
Frobenius sum and the full mixed b/transverse sum are retained, without
dimension constants or division by h or frequency. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

theorem actualScaledJointSecond_tt_fourier_norm_sum
    (h : ℝ) (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    (∑ ij : ι × ι, ‖actualComplexTestToL2
      (actualTransverseFourierFiberTest
        (actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
          (0,EuclideanSpace.basisFun ι ℝ ij.1) f)
        (actualScaledJointSecond_contDiff h _ _ f hf)
        (actualScaledJointSecond_hasCompactSupport h _ _ f hc) ξ)‖^2) =
      (h^2*‖ξ‖^2)^2*‖actualComplexTestToL2 (actualTransverseFourierFiberTest f hf hc ξ)‖^2 := by
  classical
  have hEach (ij : ι × ι) :
      ‖actualComplexTestToL2
        (actualTransverseFourierFiberTest
          (actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
            (0,EuclideanSpace.basisFun ι ℝ ij.1) f)
          (actualScaledJointSecond_contDiff h _ _ f hf)
          (actualScaledJointSecond_hasCompactSupport h _ _ f hc) ξ)‖^2 =
      (-h^2*ξ ij.1*ξ ij.2)^2*
        ‖actualComplexTestToL2 (actualTransverseFourierFiberTest f hf hc ξ)‖^2 := by
    have heq := actualScaledJointSecond_tt_fourier_test h f hf hc ij.1 ij.2 ξ
    have hn := congrArg (fun v : TestFunction (⊤ : TopologicalSpace.Opens B) ℂ (⊤ : ℕ∞) =>
      ‖actualComplexTestToL2 v‖^2) heq
    rw [actualComplexTestToL2_complex_smul_norm_sq] at hn
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] using hn
  rw [show (∑ ij : ι × ι, ‖actualComplexTestToL2
      (actualTransverseFourierFiberTest
        (actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
          (0,EuclideanSpace.basisFun ι ℝ ij.1) f)
        (actualScaledJointSecond_contDiff h _ _ f hf)
        (actualScaledJointSecond_hasCompactSupport h _ _ f hc) ξ)‖^2) =
      ∑ ij : ι × ι, (-h^2*ξ ij.1*ξ ij.2)^2*
        ‖actualComplexTestToL2 (actualTransverseFourierFiberTest f hf hc ξ)‖^2 from
    Finset.sum_congr rfl (fun ij _ => hEach ij)]
  rw [Fintype.sum_prod_type]
  let N : ℝ := ‖actualComplexTestToL2 (actualTransverseFourierFiberTest f hf hc ξ)‖^2
  have ht : ∀ i j : ι, (-h^2*ξ i*ξ j)^2*N =
      ((h^2)^2*N)*((ξ i)^2*(ξ j)^2) := by intros; ring
  change (∑ i : ι, ∑ j : ι, (-h^2*ξ i*ξ j)^2*N) =
    (h^2*‖ξ‖^2)^2*N
  simp_rw [ht,←Finset.mul_sum]
  rw [←Finset.sum_mul]
  simp only [←EuclideanSpace.real_norm_sq_eq]
  dsimp only [N]
  ring

theorem actualScaledJointSecond_bt_fourier_norm_sum
    (h : ℝ) (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    (∑ i : ι, ‖actualComplexTestToL2
      (actualTransverseFourierFiberTest
        (actualScaledJointSecond h e (0,EuclideanSpace.basisFun ι ℝ i) f)
        (actualScaledJointSecond_contDiff h _ _ f hf)
        (actualScaledJointSecond_hasCompactSupport h _ _ f hc) ξ)‖^2) =
      (h^2*‖ξ‖^2)*‖actualComplexTestToL2
        (h • actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ))‖^2 := by
  classical
  dsimp only
  have hEach (i : ι) :
      ‖actualComplexTestToL2
        (actualTransverseFourierFiberTest
          (actualScaledJointSecond h (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
            (0,EuclideanSpace.basisFun ι ℝ i) f)
          (actualScaledJointSecond_contDiff h _ _ f hf)
          (actualScaledJointSecond_hasCompactSupport h _ _ f hc) ξ)‖^2 =
      (h*ξ i)^2*‖actualComplexTestToL2
        (h • actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ))‖^2 := by
    have heq := actualScaledJointSecond_bt_fourier_test h f hf hc i ξ
    have hn := congrArg (fun v : TestFunction (⊤ : TopologicalSpace.Opens B) ℂ (⊤ : ℕ∞) =>
      ‖actualComplexTestToL2 v‖^2) heq
    rw [actualComplexTestToL2_complex_smul_norm_sq] at hn
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] using hn
  calc
    _ = ∑ i : ι, (h*ξ i)^2*‖actualComplexTestToL2
        (h • actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ))‖^2 :=
      Finset.sum_congr rfl (fun i _ => hEach i)
    _ = _ := by
      simp only [mul_pow]
      rw [←Finset.sum_mul,←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq]

end WeightedCalderon.TransverseFourier
end
