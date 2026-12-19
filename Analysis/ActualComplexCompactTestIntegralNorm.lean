module
public import ActualComplexCompactTestRealPair
/-! Literal complex compact-test Lebesgue L2 squared norms and scalar
multiplication, for integrating the actual Fourier fibers. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem actualComplexTestToL2_norm_sq_integral
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    ‖actualComplexTestToL2 v‖^2 = ∫ x : Space n, ‖v x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actualComplexTestToL2_coe_ae v] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

theorem actualComplexTestToL2_complex_smul_norm_sq (c : ℂ)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    ‖actualComplexTestToL2 (c • v)‖^2 = ‖c‖^2*‖actualComplexTestToL2 v‖^2 := by
  rw [actualComplexTestToL2_norm_sq_integral,actualComplexTestToL2_norm_sq_integral]
  simp only [smul_apply,norm_smul,mul_pow]
  exact integral_const_mul _ _

theorem actualComplexTestToL2_real_smul_norm_sq (c : ℝ)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    ‖actualComplexTestToL2 (c • v)‖^2 = c^2*‖actualComplexTestToL2 v‖^2 := by
  rw [actualComplexTestToL2_norm_sq_integral,actualComplexTestToL2_norm_sq_integral]
  simp only [smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact integral_const_mul _ _

end WeightedCalderon.CompactTest
end
