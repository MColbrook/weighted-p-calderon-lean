module
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic
/-! Exact interior energy elimination in a genuine complete zero-trace subspace.
The actual orthogonal projection is constructed by Mathlib's Hilbert projection
theorem, not supplied as a minimum-energy certificate. This is the Hilbert core
of manuscript Theorem4.2; physical collar/trace realization is separate.
Reuse: Mathlib Projection.Basic/Minimal, Zhouhang Zhou, Frederic Dupuis and
Heather Macbeth, Apache-2.0. New assembly: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (M : Submodule ℝ Y) [CompleteSpace M]

theorem interior_energy_orthogonal_decomposition (y : Y) (m : M) :
    ‖y+(m:Y)‖^2 = ‖y-M.starProjection y‖^2 +
      ‖M.starProjection y+(m:Y)‖^2 := by
  have ho := M.starProjection_inner_eq_zero y
    (M.starProjection y+(m:Y)) (M.add_mem (M.starProjection_apply_mem y) m.property)
  have he : y+(m:Y) = (y-M.starProjection y)+(M.starProjection y+(m:Y)) := by abel
  rw [he]
  simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho)

theorem interior_energy_minimum_le (y : Y) (m : M) :
    ‖y-M.starProjection y‖^2 ≤ ‖y+(m:Y)‖^2 := by
  rw [interior_energy_orthogonal_decomposition M y m]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem interior_energy_minimum_eq_iff (y : Y) (m : M) :
    ‖y+(m:Y)‖^2 = ‖y-M.starProjection y‖^2 ↔
      m = -M.orthogonalProjectionOnto y := by
  constructor
  · intro h
    have hd := interior_energy_orthogonal_decomposition M y m
    have hs : ‖M.starProjection y+(m:Y)‖^2 = 0 := by linarith
    have hn : ‖M.starProjection y+(m:Y)‖ = 0 := (sq_eq_zero_iff).mp hs
    have hz : M.starProjection y+(m:Y)=0 := norm_eq_zero.mp hn
    apply Subtype.ext
    change (m:Y) = -M.starProjection y
    calc
      _ = (M.starProjection y+(m:Y))-M.starProjection y := by abel
      _ = _ := by rw [hz]; simp
  · intro h
    rw [h,interior_energy_orthogonal_decomposition M y (-M.orthogonalProjectionOnto y)]
    simp only [Submodule.coe_neg,Submodule.coe_orthogonalProjectionOnto_apply,
      add_neg_cancel,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem interior_energy_exists_unique_minimizer (y : Y) :
    ∃! m : M, ‖y+(m:Y)‖^2 = ‖y-M.starProjection y‖^2 := by
  refine ⟨-M.orthogonalProjectionOnto y,?_,?_⟩
  · exact (interior_energy_minimum_eq_iff M y _).mpr rfl
  · intro m hm
    exact (interior_energy_minimum_eq_iff M y m).mp hm

theorem interior_energy_lift_independence (y z : Y) (h : y-z ∈ M) :
    y-M.starProjection y = z-M.starProjection z := by
  have hp : M.starProjection y-M.starProjection z = y-z := by
    simpa only [map_sub] using (M.starProjection_eq_self_iff.mpr h)
  apply sub_eq_zero.mp
  calc
    _ = (y-z)-(M.starProjection y-M.starProjection z) := by abel
    _ = 0 := by rw [hp]; simp

end WeightedCalderon.ExteriorHilbert
end
