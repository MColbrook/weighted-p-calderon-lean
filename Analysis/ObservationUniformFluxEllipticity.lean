module
public import FluxDerivative
public import WeakProblem
/-! The true original p-flux derivative has a positive UNIFORM ellipticity
constant on an actual positive background band. This exposes the numerical
lower bound used on the constructed observation room.
Codex AI; exact attributed flux-derivative bounds and
Mathlib real powers are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem uniform_flux_derivative_lower_bound_on_band
    {n : ℕ} (U : Set (Space n)) (p c delta : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hdelta : 0 < delta)
    (gamma : Space n → ℝ) (a : Space n → Space n)
    (hgamma : ∀ x ∈ U, c ≤ gamma x)
    (hband : ∀ x ∈ U, delta ≤ ‖a x‖) :
    0 < c * delta ^ (p - 2) ∧
      ∀ x ∈ U, ∀ v : Space n,
        (c * delta ^ (p - 2)) * ‖v‖ ^ 2 ≤
          ⟪v, WeightedCalderon.fluxDerivative p (gamma x) (a x) v⟫_ℝ := by
  refine ⟨mul_pos hc (Real.rpow_pos_of_pos hdelta _), ?_⟩
  intro x hx v
  have hg : 0 ≤ gamma x := (lt_of_lt_of_le hc (hgamma x hx)).le
  have hne : a x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hdelta (hband x hx))
  have hpow : delta ^ (p - 2) ≤ ‖a x‖ ^ (p - 2) :=
    Real.rpow_le_rpow hdelta.le (hband x hx) (by linarith)
  have hcoeff : c * delta ^ (p - 2) ≤ gamma x * ‖a x‖ ^ (p - 2) :=
    mul_le_mul (hgamma x hx) hpow (Real.rpow_nonneg hdelta.le _) hg
  have hmin : min 1 (p - 1) = (1 : ℝ) := min_eq_left (by linarith)
  have hlower := (WeightedCalderon.fluxDerivative_bounds p (gamma x) hg (a x) v hne).1
  rw [hmin, mul_one] at hlower
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)).trans hlower

end WeightedCalderon.ObservationGeometry
