module
public import SchwartzRealPairBochner

/-! Genuine integrability of every (1+norm)^N Schwartz moment. The elementary
two-region polynomial inequality reduces it to the actual pinned moments.
Codex AI; Mathlib Schwartz integration reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory
open scoped SchwartzMap
set_option autoImplicit false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_schwartz_one_add_norm_pow (g : 𝓢(E,ℂ)) (N : ℕ) :
    Integrable (fun ξ : E => (1+‖ξ‖)^N*‖g ξ‖) := by
  have h0 : Integrable (fun ξ : E => ‖g ξ‖) := g.integrable.norm
  have hN : Integrable (fun ξ : E => ‖ξ‖^N*‖g ξ‖) := g.integrable_pow_mul volume N
  apply ((h0.add hN).const_mul ((2:ℝ)^N)).mono'
    (((continuous_const.add continuous_id.norm).pow N).mul g.continuous.norm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    change ‖(1+‖ξ‖)^N*‖g ξ‖‖≤(2:ℝ)^N*(‖g ξ‖+‖ξ‖^N*‖g ξ‖)
    rw [Real.norm_of_nonneg (by positivity : 0≤(1+‖ξ‖)^N*‖g ξ‖)]
    have hp : (1+‖ξ‖)^N≤(2:ℝ)^N*(1+‖ξ‖^N) := by
      by_cases hξ : ‖ξ‖≤1
      · have hh : (1+‖ξ‖)^N≤(2:ℝ)^N := by gcongr;linarith
        exact hh.trans (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg ξ) N)))
      · have hh : 1+‖ξ‖≤2*‖ξ‖ := by linarith
        calc
          _ ≤ (2*‖ξ‖)^N := pow_le_pow_left₀ (by positivity) hh N
          _ = (2:ℝ)^N*‖ξ‖^N := mul_pow _ _ _
          _ ≤ (2:ℝ)^N*(1+‖ξ‖^N) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg (g ξ))).trans_eq (by ring))

end WeightedCalderon.GreenSource
