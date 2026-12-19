module
public import ActualTransverseFourierDifferentialSymbol
public import ActualTransverseFourierFiberTest
/-! Actual transverse partial Fourier conjugation of the literal product
operator -h^2 d_b^2 + K(b)(-h^2 Delta_z) to the accepted complex
one-dimensional L_{mu,h}, with mu=h^2*|xi|^2, including mu=0.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

def actualProductPositiveFamily (h : ℝ) (K : B → ℝ) (f : B × T → ℂ) : B × T → ℂ :=
  fun q => (-Complex.ofReal (h^2))*
    actualJointDirectionalDerivative (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
      (actualJointDirectionalDerivative (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f) q +
    (Complex.ofReal (K q.1)*(-Complex.ofReal (h^2)))*actualTransverseLaplacian f q

theorem actualProductPositiveFamily_contDiff
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualProductPositiveFamily h K f) := by
  have hbb := actualJointDirectionalDerivative_contDiff
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) _
      (actualJointDirectionalDerivative_contDiff
        (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f hf)
  have hzz := actualTransverseLaplacian_contDiff f hf
  have hco : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold actualProductPositiveFamily
  fun_prop

theorem actualProductPositiveFamily_hasCompactSupport
    (h : ℝ) (K : B → ℝ) (f : B × T → ℂ) (hc : HasCompactSupport f) :
    HasCompactSupport (actualProductPositiveFamily h K f) := by
  have hbb := actualJointDirectionalDerivative_hasCompactSupport
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) _
      (actualJointDirectionalDerivative_hasCompactSupport
        (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) f hc)
  have hzz := actualTransverseLaplacian_hasCompactSupport f hc
  exact hbb.mul_left.add hzz.mul_left

theorem actualPartialAngularFourier_product_intertwining
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) (p : B) :
    actualPartialAngularFourier (actualProductPositiveFamily h K f) p ξ =
      actualComplexOneDimensionalFourierFiber h (h^2*‖ξ‖^2) K hK
        (actualTransverseFourierFiberTest f hf hc ξ) p := by
  let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
  let bb : B × T → ℂ := actualJointDirectionalDerivative e (actualJointDirectionalDerivative e f)
  have hbb := actualJointDirectionalDerivative_contDiff e _
    (actualJointDirectionalDerivative_contDiff e f hf)
  have hcbb := actualJointDirectionalDerivative_hasCompactSupport e _
    (actualJointDirectionalDerivative_hasCompactSupport e f hc)
  have hzz := actualTransverseLaplacian_contDiff f hf
  have hczz := actualTransverseLaplacian_hasCompactSupport f hc
  have hco : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hb : ContDiff ℝ ∞ (fun q : B × T => (-Complex.ofReal (h^2))*bb q) :=
    contDiff_const.mul hbb
  have hz : ContDiff ℝ ∞ (fun q : B × T =>
      (Complex.ofReal (K q.1)*(-Complex.ofReal (h^2)))*actualTransverseLaplacian f q) := by
    fun_prop
  change actualPartialAngularFourier
    (fun q => (-Complex.ofReal (h^2))*bb q+
      (Complex.ofReal (K q.1)*(-Complex.ofReal (h^2)))*actualTransverseLaplacian f q) p ξ = _
  rw [actualPartialAngularFourier_add _ _ hb hcbb.mul_left hz hczz.mul_left,
    actualPartialAngularFourier_smul bb (fun _ => -Complex.ofReal (h^2)),
    actualPartialAngularFourier_smul (actualTransverseLaplacian f)
      (fun q => Complex.ofReal (K q)*(-Complex.ofReal (h^2))),
    actualPartialAngularFourier_transverse_laplacian f hf hc]
  rw [actualComplexOneDimensionalFourierFiber_literal]
  simp only [add_apply,smul_apply,actualComplexTestMultiplier_apply,
    actualTransverseFourierFiberTest_apply,actualTransverseFourierFiberTest_second,
    RCLike.real_smul_eq_coe_mul,smul_eq_mul]
  change (-Complex.ofReal (h^2))*actualPartialAngularFourier bb p ξ+
    (Complex.ofReal (K p)*(-Complex.ofReal (h^2)))*
      ((-Complex.ofReal (‖ξ‖^2))*actualPartialAngularFourier f p ξ) =
    Complex.ofReal (-h^2)*actualPartialAngularFourier bb p ξ+
      Complex.ofReal (h^2*‖ξ‖^2)*
        (Complex.ofReal (K p)*actualPartialAngularFourier f p ξ)
  push_cast
  ring

theorem actualTransverseFourierFiberTest_product_operator
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    actualTransverseFourierFiberTest (actualProductPositiveFamily h K f)
        (actualProductPositiveFamily_contDiff h K hK f hf)
        (actualProductPositiveFamily_hasCompactSupport h K f hc) ξ =
      actualComplexOneDimensionalFourierFiber h (h^2*‖ξ‖^2) K hK
        (actualTransverseFourierFiberTest f hf hc ξ) := by
  ext p
  exact actualPartialAngularFourier_product_intertwining h K hK f hf hc ξ p

end WeightedCalderon.TransverseFourier
end
