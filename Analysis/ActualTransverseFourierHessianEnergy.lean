module
public import ActualTransverseFourierHessianNormIdentities
public import ActualTransverseFourierFiberEstimates
public import ActualTransverseFourierPlancherelTransfer
/-! Genuine integrated partial-Fourier Hessian-block estimates.
The proofs APPLY the actual complex fibers and use the proved product
Plancherel/Fubini theorem, rather than the separate direct energy argument.
All constants depend only on the coefficient bounds. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

private theorem actual_one_squared_fourier_estimate
    (F G : B × T → ℂ) (hF : ContDiff ℝ ∞ F) (hcF : HasCompactSupport F)
    (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G) (C : ℝ)
    (hb : ∀ ξ, ‖actualComplexTestToL2 (actualTransverseFourierFiberTest F hF hcF ξ)‖^2 ≤
      C*‖actualComplexTestToL2 (actualTransverseFourierFiberTest G hG hcG ξ)‖^2) :
    (∫ q : B × T, ‖F q‖^2) ≤ C*(∫ q : B × T, ‖G q‖^2) := by
  have h := actualTransverseFourier_sum_squared_estimate
    (σ := Fin 1) (fun _ => F) (fun _ => hF) (fun _ => hcF) G hG hcG C
    (fun ξ => by simpa only [Fin.sum_univ_one] using hb ξ)
  simpa only [Fin.sum_univ_one] using h

theorem actual_partial_fourier_bb_energy
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤K x) (hupper : ∀ x,|K x|≤C)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    (∫ q : B × T, ‖actualScaledJointSecond h e e f q‖^2) ≤
      (1+C/κ)^2*(∫ q : B × T, ‖actualProductPositiveFamily h K f q‖^2) := by
  let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
  let F := actualScaledJointSecond h e e f
  let G := actualProductPositiveFamily h K f
  have hF := actualScaledJointSecond_contDiff h e e f hf
  have hcF := actualScaledJointSecond_hasCompactSupport h e e f hc
  have hG := actualProductPositiveFamily_contDiff h K hK f hf
  have hcG := actualProductPositiveFamily_hasCompactSupport h K f hc
  apply actual_one_squared_fourier_estimate F G hF hcF hG hcG ((1+C/κ)^2)
  intro ξ
  rw [actualScaledJointSecond_bb_fourier_test]
  have hb := (actualPartialAngularFourier_product_fiber_estimates
    h K hK κ C hκ hC hlower hupper f hf hc ξ).2.2.1
  have hp : 0≤1+C/κ := add_nonneg (by norm_num) (div_nonneg hC hκ.le)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))).mpr hb
  simpa only [mul_pow] using hs

theorem actual_partial_fourier_tt_energy
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤K x) (hupper : ∀ x,|K x|≤C)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑ ij : ι × ι, ∫ q : B × T,
      ‖actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
        (0,EuclideanSpace.basisFun ι ℝ ij.1) f q‖^2) ≤
      (κ⁻¹)^2*(∫ q : B × T, ‖actualProductPositiveFamily h K f q‖^2) := by
  let F : ι × ι → B × T → ℂ := fun ij =>
    actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
      (0,EuclideanSpace.basisFun ι ℝ ij.1) f
  have hF : ∀ ij, ContDiff ℝ ∞ (F ij) := fun ij => actualScaledJointSecond_contDiff h _ _ f hf
  have hcF : ∀ ij, HasCompactSupport (F ij) := fun ij =>
    actualScaledJointSecond_hasCompactSupport h _ _ f hc
  apply actualTransverseFourier_sum_squared_estimate F hF hcF
    (actualProductPositiveFamily h K f)
    (actualProductPositiveFamily_contDiff h K hK f hf)
    (actualProductPositiveFamily_hasCompactSupport h K f hc) ((κ⁻¹)^2)
  intro ξ
  change (∑ ij : ι × ι, ‖actualComplexTestToL2
    (actualTransverseFourierFiberTest
      (actualScaledJointSecond h (0,EuclideanSpace.basisFun ι ℝ ij.2)
        (0,EuclideanSpace.basisFun ι ℝ ij.1) f) _ _ ξ)‖^2) ≤ _
  rw [actualScaledJointSecond_tt_fourier_norm_sum]
  have hb := (actualPartialAngularFourier_product_fiber_estimates
    h K hK κ C hκ hC hlower hupper f hf hc ξ).2.1
  have hp : 0≤h^2*‖ξ‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs := (sq_le_sq₀ (mul_nonneg hp (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hκ.le) (norm_nonneg _))).mpr hb
  simpa only [mul_pow] using hs

theorem actual_partial_fourier_bt_energy
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤K x) (hupper : ∀ x,|K x|≤C)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    (∑ i : ι, ∫ q : B × T,
      ‖actualScaledJointSecond h e (0,EuclideanSpace.basisFun ι ℝ i) f q‖^2) ≤
      κ⁻¹*(∫ q : B × T, ‖actualProductPositiveFamily h K f q‖^2) := by
  let e : B × T := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
  let F : ι → B × T → ℂ := fun i =>
    actualScaledJointSecond h e (0,EuclideanSpace.basisFun ι ℝ i) f
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => actualScaledJointSecond_contDiff h _ _ f hf
  have hcF : ∀ i, HasCompactSupport (F i) := fun i =>
    actualScaledJointSecond_hasCompactSupport h _ _ f hc
  apply actualTransverseFourier_sum_squared_estimate F hF hcF
    (actualProductPositiveFamily h K f)
    (actualProductPositiveFamily_contDiff h K hK f hf)
    (actualProductPositiveFamily_hasCompactSupport h K f hc) κ⁻¹
  intro ξ
  change (∑ i : ι, ‖actualComplexTestToL2
    (actualTransverseFourierFiberTest
      (actualScaledJointSecond h e (0,EuclideanSpace.basisFun ι ℝ i) f) _ _ ξ)‖^2) ≤ _
  rw [actualScaledJointSecond_bt_fourier_norm_sum]
  exact (actualPartialAngularFourier_product_fiber_estimates
    h K hK κ C hκ hC hlower hupper f hf hc ξ).2.2.2

end WeightedCalderon.TransverseFourier
end
