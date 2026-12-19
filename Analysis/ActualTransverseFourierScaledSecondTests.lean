module
public import ActualTransverseFourierFiberTest
public import ActualTransverseFourierDifferentialSymbol
public import ActualPartialAngularFourierAlgebra
/-! Actual scaled second-derivative compact families and their constructed
partial Fourier tests. These are literal original derivatives, including mixed
and all transverse Hessian entries. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

def actualScaledJointSecond (h : ℝ) (v w : B × T) (f : B × T → ℂ) : B × T → ℂ :=
  fun q => Complex.ofReal (h^2)*actualJointDirectionalDerivative w
    (actualJointDirectionalDerivative v f) q

theorem actualScaledJointSecond_contDiff (h : ℝ) (v w : B × T)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualScaledJointSecond h v w f) :=
  contDiff_const.mul (actualJointDirectionalDerivative_contDiff w _
    (actualJointDirectionalDerivative_contDiff v f hf))

theorem actualScaledJointSecond_hasCompactSupport (h : ℝ) (v w : B × T)
    (f : B × T → ℂ) (hc : HasCompactSupport f) :
    HasCompactSupport (actualScaledJointSecond h v w f) :=
  (actualJointDirectionalDerivative_hasCompactSupport w _
    (actualJointDirectionalDerivative_hasCompactSupport v f hc)).mul_left

theorem actualScaledJointSecond_bb_fourier_test
    (h : ℝ) (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    actualTransverseFourierFiberTest (actualScaledJointSecond h e e f)
      (actualScaledJointSecond_contDiff h e e f hf)
      (actualScaledJointSecond_hasCompactSupport h e e f hc) ξ =
      h^2 • actualComplexCoordinateTestDerivative 0
        (actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ)) := by
  dsimp only
  ext p
  simp only [actualTransverseFourierFiberTest_apply,smul_apply,
    RCLike.real_smul_eq_coe_mul,actualTransverseFourierFiberTest_second]
  unfold actualScaledJointSecond
  rw [actualPartialAngularFourier_smul _ (fun _ => Complex.ofReal (h^2))]
  congr 1

theorem actualScaledJointSecond_tt_fourier_test
    (h : ℝ) (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : ι) (ξ : T) :
    let v : B × T := (0,EuclideanSpace.basisFun ι ℝ j)
    let w : B × T := (0,EuclideanSpace.basisFun ι ℝ i)
    actualTransverseFourierFiberTest (actualScaledJointSecond h v w f)
      (actualScaledJointSecond_contDiff h v w f hf)
      (actualScaledJointSecond_hasCompactSupport h v w f hc) ξ =
      Complex.ofReal (-h^2*ξ i*ξ j) • actualTransverseFourierFiberTest f hf hc ξ := by
  dsimp only
  ext p
  simp only [actualTransverseFourierFiberTest_apply,smul_apply,smul_eq_mul]
  unfold actualScaledJointSecond
  rw [actualPartialAngularFourier_smul _ (fun _ => Complex.ofReal (h^2))]
  have hFun : actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ i)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j) f) =
      (fun q => fderiv ℝ (fun r => fderiv ℝ f r (0,EuclideanSpace.basisFun ι ℝ j)) q
        (0,EuclideanSpace.basisFun ι ℝ i)) := by
    funext q
    rfl
  rw [hFun,actualPartialAngularFourier_transverse_second f hf hc]
  simp only [EuclideanSpace.inner_basisFun_real]
  push_cast
  ring

theorem actualScaledJointSecond_bt_fourier_test
    (h : ℝ) (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : ι) (ξ : T) :
    let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    let w : B × T := (0,EuclideanSpace.basisFun ι ℝ i)
    actualTransverseFourierFiberTest (actualScaledJointSecond h e w f)
      (actualScaledJointSecond_contDiff h e w f hf)
      (actualScaledJointSecond_hasCompactSupport h e w f hc) ξ =
      (Complex.I*Complex.ofReal (h*ξ i)) •
        (h • actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ)) := by
  dsimp only
  ext p
  simp only [actualTransverseFourierFiberTest_apply,smul_apply,
    RCLike.real_smul_eq_coe_mul,smul_eq_mul,actualTransverseFourierFiberTest_first]
  unfold actualScaledJointSecond
  rw [actualPartialAngularFourier_smul _ (fun _ => Complex.ofReal (h^2))]
  let df : B × T → ℂ := actualJointDirectionalDerivative
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f
  have hdf := actualJointDirectionalDerivative_contDiff
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f hf
  have hcdf := actualJointDirectionalDerivative_hasCompactSupport
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f hc
  have hFun : actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ i) df =
      (fun q => fderiv ℝ df q (0,EuclideanSpace.basisFun ι ℝ i)) := rfl
  rw [hFun,actualPartialAngularFourier_transverse_lineDeriv df hdf hcdf]
  simp only [EuclideanSpace.inner_basisFun_real]
  change Complex.ofReal (h^2)*(Complex.I*Complex.ofReal (ξ i)*
    actualPartialAngularFourier df p ξ) =
    (Complex.I*Complex.ofReal (h*ξ i))*
      (Complex.ofReal h*actualPartialAngularFourier df p ξ)
  push_cast
  ring

end WeightedCalderon.TransverseFourier
end
