module
public import NumeralContext
/-! Exact kernel-checked real cancellation for the genuine source height/radius
energy and Poincare separation. The forcing-radius condition is retained.
No native computation or numerical axiom. Codex AI;
Mathlib ordered-field arithmetic. -/
@[expose] public section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false

theorem upper_strip_height_measure_cancel
    (C G R δ M V E S H : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hR : 0 < R) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hMR : M*R ≤ δ)
    (hE : E ≤ G*(δ^2/R^2+M^2)*V)
    (hsep : (δ/2)^2*H^2 ≤ C*R^2*E*S) :
    H^2 ≤ 8*C*G*V*S := by
  have hsq : (M*R)^2 ≤ δ^2 :=
    pow_le_pow_left₀ (mul_nonneg hM hR.le) hMR 2
  have hload : M^2 ≤ δ^2/R^2 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by convert! hsq using 1 <;> ring)
  have hsum : δ^2/R^2+M^2 ≤ 2*(δ^2/R^2) := by linarith only [hload]
  have he2 : E ≤ 2*G*(δ^2/R^2)*V :=
    hE.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum hG) hV).trans_eq (by ring))
  have hscaled : C*R^2*E*S ≤ (δ/2)^2*(8*C*G*V*S) := calc
    _ ≤ C*R^2*(2*G*(δ^2/R^2)*V)*S :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he2 (mul_nonneg hC (sq_nonneg R))) hS
    _ = _ := by field_simp [ne_of_gt hR] <;> ring
  exact le_of_mul_le_mul_left (hsep.trans hscaled)
    (sq_pos_of_pos (div_pos hδ (by norm_num)))

end WeightedCalderon.CriticalRegularity
