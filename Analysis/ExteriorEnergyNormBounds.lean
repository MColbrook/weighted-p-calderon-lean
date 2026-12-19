module
public import ExteriorReducedSource
/-! Explicit two-sided product energy bounds for the common exterior form.
Constants depend only on the actual bounded lift norm. No norm-equivalence
certificate is an input. This is the Hilbert estimate in manuscript (4.2);
physical collar/trace geometry is separate.
Reuse: Mathlib norm/operator estimates, Apache-2.0.
New proofs: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
set_option autoImplicit false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (M : Submodule ℝ Y) (L : X →L[ℝ] Y)

private theorem norm_add_sq_le (y z : Y) :
    ‖y+z‖^2 ≤ 2*‖y‖^2+2*‖z‖^2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg (y+z)) (norm_add_le y z) 2
  nlinarith [sq_nonneg (‖y‖-‖z‖)]

private theorem lift_norm_sq_le (x : X) :
    ‖L x‖^2 ≤ ‖L‖^2*‖x‖^2 := by
  calc
    ‖L x‖^2 ≤ (‖L‖*‖x‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg (L x)) (L.le_opNorm x) 2
    _ = ‖L‖^2*‖x‖^2 := by ring

theorem extended_energy_product_bound_constant_pos :
    0 < 3+2*‖L‖^2 := by positivity

theorem extended_energy_upper_product_bound (x : X) (m : M) :
    ‖x‖^2+‖L x+(m:Y)‖^2 ≤
      (3+2*‖L‖^2)*(‖x‖^2+‖m‖^2) := by
  have ha := norm_add_sq_le (L x) (m:Y)
  have hl := lift_norm_sq_le L x
  have hm : ‖(m:Y)‖=‖m‖ := rfl
  rw [hm] at ha
  have hp : 0 ≤ ‖L‖^2*‖m‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖m‖]

theorem extended_energy_lower_product_bound (x : X) (m : M) :
    ‖x‖^2+‖m‖^2 ≤
      (3+2*‖L‖^2)*(‖x‖^2+‖L x+(m:Y)‖^2) := by
  have hm : (m:Y) = (L x+(m:Y))+(-L x) := by abel
  have ha := norm_add_sq_le (L x+(m:Y)) (-L x)
  rw [←hm,norm_neg] at ha
  have hl := lift_norm_sq_le L x
  have hmnorm : ‖(m:Y)‖=‖m‖ := rfl
  rw [hmnorm] at ha
  have hp : 0 ≤ ‖L‖^2*‖L x+(m:Y)‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖L x+(m:Y)‖]

end WeightedCalderon.ExteriorHilbert
end
