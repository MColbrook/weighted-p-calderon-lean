module

public import CappedChartGlobalPositionBounds
public import CappedChartFluxScalePrimitive

/-! A true affine coordinate segment stays in the attained physical norm ball.
This discharges every intermediate state from the two actual endpoint bounds;
it supplies no gradient band and uses no constitutive zero-floor. Reuse Mathlib
convex closed balls and literal continuous-linear-map arithmetic.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem norm_coordinate_line_le_of_endpoints {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) (a b μ : ℝ)
    (hab : a≤b) (ha : ‖M (z+a • EuclideanSpace.single k 1)‖≤μ)
    (hb : ‖M (z+b • EuclideanSpace.single k 1)‖≤μ) :
    ∀ t∈Icc a b,‖M (z+t • EuclideanSpace.single k 1)‖≤μ := by
  intro t ht
  rcases lt_or_eq_of_le hab with hab|hab
  · let θ : ℝ := (t-a)/(b-a)
    have hden : 0<b-a := sub_pos.mpr hab
    have hθ0 : 0≤θ := div_nonneg (sub_nonneg.mpr ht.1) hden.le
    have hθ1 : θ≤1 := (div_le_one hden).mpr (by linarith only [ht.2])
    have hsum : (1-θ)+θ=1 := by ring
    have htEq : (1-θ)*a+θ*b=t := by
      dsimp only [θ]
      field_simp
      <;> ring
    have heq : M (z+t • EuclideanSpace.single k 1)=
        (1-θ) • M (z+a • EuclideanSpace.single k 1)+
          θ • M (z+b • EuclideanSpace.single k 1) := by
      simp only [map_add,map_smul,smul_add,smul_smul]
      rw [←htEq]
      module
    have hh := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) μ)
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using ha)
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
      (sub_nonneg.mpr hθ1) hθ0 hsum
    rw [←heq] at hh
    simpa only [Metric.mem_closedBall,dist_zero_right] using hh
  · subst b
    have ht' : t=a := le_antisymm ht.2 ht.1
    simpa only [ht'] using ha

end WeightedCalderon.CriticalRegularity
