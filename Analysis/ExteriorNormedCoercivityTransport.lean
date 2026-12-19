module
public import ExteriorEquivariantReducedSource
import Mathlib.Tactic
/-! Minimal normed-space coercivity transport, with no unused exterior
inner-product instance. Same quantitative proof as the attributed
accepted actual exterior energy transport. This avoids unfolding
the concrete partial-trace kernel's Hilbert instance merely to
transport its norm lower bound. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X₁ X₂ : Type*}
variable [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
variable [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
theorem actual_normed_exterior_coercivity_of_equiv_energy
    (J : X₂ ≃L[ℝ] X₁)
    (B₁ : X₁→L[ℝ]X₁→L[ℝ]ℝ) (B₂ : X₂→L[ℝ]X₂→L[ℝ]ℝ)
    (hB₁ : IsCoercive B₁) (hCov : ∀ x w,B₁ (J x) (J w)=B₂ x w) :
    IsCoercive B₂ := by
  obtain ⟨α,hα,hLower⟩ := hB₁
  let C : ℝ := ‖J.symm.toContinuousLinearMap‖+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨α/C^2,by positivity,?_⟩
  intro x
  have hNorm : ‖x‖≤C*‖J x‖ := by
    calc
      _ ≤ ‖J.symm.toContinuousLinearMap‖*‖J x‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe,J.symm_apply_apply] using
          J.symm.toContinuousLinearMap.le_opNorm (J x)
      _ ≤ C*‖J x‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  have hSq := (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg hC.le (norm_nonneg (J x)))).mpr hNorm
  rw [mul_pow] at hSq
  calc
    (α/C^2)*‖x‖*‖x‖=(α/C^2)*‖x‖^2 := by ring
    _ ≤ (α/C^2)*(C^2*‖J x‖^2) :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = α*‖J x‖^2 := by field_simp [hC.ne']
    _ = α*‖J x‖*‖J x‖ := by ring
    _ ≤ B₁ (J x) (J x) := hLower (J x)
    _ = B₂ x x := hCov x x


end WeightedCalderon.ExteriorHilbert
