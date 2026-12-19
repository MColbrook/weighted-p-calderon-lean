module
public import ActualPartialAngularFourierProductPlancherel
public import ActualTransverseFourierFiberTest
public import ActualComplexCompactTestIntegralNorm
/-! Actual Plancherel transfers fiber estimates to the original product-space
Lebesgue energy. All required source/fiber integrabilities are derived.
The angular normalization cancels as a strictly positive common factor.
No Fourier or integrability certificate is an input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

theorem actualTransverseFourierFiber_norm_sq_integrable
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun ξ => ‖actualComplexTestToL2
      (actualTransverseFourierFiberTest f hf hc ξ)‖^2) := by
  have h := (actualPartialAngularFourier_norm_sq_integrable_product f hf hc).integral_prod_right
  apply h.congr
  exact Eventually.of_forall fun ξ => by
    simpa only [actualTransverseFourierFiberTest_apply] using
      (actualComplexTestToL2_norm_sq_integral
        (actualTransverseFourierFiberTest f hf hc ξ)).symm

theorem actualTransverseFourierFiber_squared_plancherel
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ ξ, ‖actualComplexTestToL2 (actualTransverseFourierFiberTest f hf hc ξ)‖^2) =
      (2*Real.pi)^(Fintype.card ι)*(∫ q : B × T, ‖f q‖^2) := by
  calc
    _ = ∫ ξ, ∫ p : B, ‖actualPartialAngularFourier f p ξ‖^2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        simpa only [actualTransverseFourierFiberTest_apply] using
          actualComplexTestToL2_norm_sq_integral (actualTransverseFourierFiberTest f hf hc ξ)
    _ = _ := actualPartialAngularFourier_plancherel_product f hf hc

theorem actualTransverseFourier_sum_squared_estimate
    {σ : Type} [Fintype σ] (F : σ → B × T → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hcF : ∀ j, HasCompactSupport (F j))
    (G : B × T → ℂ) (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G)
    (C : ℝ)
    (hBound : ∀ ξ, (∑ j, ‖actualComplexTestToL2
        (actualTransverseFourierFiberTest (F j) (hF j) (hcF j) ξ)‖^2) ≤
      C*‖actualComplexTestToL2 (actualTransverseFourierFiberTest G hG hcG ξ)‖^2) :
    (∑ j, ∫ q : B × T, ‖F j q‖^2) ≤ C*(∫ q : B × T, ‖G q‖^2) := by
  classical
  let A := (2*Real.pi)^(Fintype.card ι)
  have hA : 0<A := by dsimp [A]; positivity
  let N : σ → T → ℝ := fun j ξ =>
    ‖actualComplexTestToL2 (actualTransverseFourierFiberTest (F j) (hF j) (hcF j) ξ)‖^2
  have hNi : ∀ j, Integrable (N j) := fun j =>
    actualTransverseFourierFiber_norm_sq_integrable (F j) (hF j) (hcF j)
  have hGi := actualTransverseFourierFiber_norm_sq_integrable G hG hcG
  have hRaw : (∫ ξ, ∑ j, N j ξ) ≤
      C*(∫ ξ, ‖actualComplexTestToL2 (actualTransverseFourierFiberTest G hG hcG ξ)‖^2) := by
    rw [←integral_const_mul]
    apply integral_mono (integrable_finset_sum _ (fun j _ => hNi j)) (hGi.const_mul C)
    exact hBound
  rw [integral_finset_sum _ (fun j _ => hNi j)] at hRaw
  change (∑ j, ∫ ξ, ‖actualComplexTestToL2
    (actualTransverseFourierFiberTest (F j) (hF j) (hcF j) ξ)‖^2) ≤ _ at hRaw
  simp_rw [actualTransverseFourierFiber_squared_plancherel] at hRaw
  rw [←Finset.mul_sum] at hRaw
  apply (mul_le_mul_iff_right₀ hA).mp
  convert hRaw using 1 <;> dsimp only [A] <;> ring

end WeightedCalderon.TransverseFourier
end
