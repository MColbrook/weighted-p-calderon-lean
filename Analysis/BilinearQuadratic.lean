module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Uniform estimates for an actual linear-plus-quadratic increment

The bounded operators are concrete inputs, with one displayed norm budget.
These elementary estimates are used for the relative squared-length input
to the scalar power reaction. Constants depend only on the common budget.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_bilinear_diagonal_sub (S : X →L[ℝ] X →L[ℝ] H) (u v : X) :
    ‖S u u - S v v‖ ≤ ‖S‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have he : S u u - S v v = S (u - v) u + S v (u - v) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    module
  rw [he]
  calc
    ‖S (u - v) u + S v (u - v)‖ ≤ ‖S (u - v) u‖ + ‖S v (u - v)‖ :=
      norm_add_le _ _
    _ ≤ ‖S‖ * ‖u - v‖ * ‖u‖ + ‖S‖ * ‖v‖ * ‖u - v‖ :=
      add_le_add (S.le_opNorm₂ _ _) (S.le_opNorm₂ _ _)
    _ = _ := by ring

def quadraticIncrement (S : X →L[ℝ] X →L[ℝ] H)
    (Q : X →L[ℝ] H) (G : H →L[ℝ] H) (u : X) : H :=
  G ((2 : ℝ) • Q u + S u u)

theorem quadraticIncrement_zero (S : X →L[ℝ] X →L[ℝ] H)
    (Q : X →L[ℝ] H) (G : H →L[ℝ] H) :
    quadraticIncrement S Q G 0 = 0 := by
  simp [quadraticIncrement]

theorem quadraticIncrement_lipschitz_bound
    (S : X →L[ℝ] X →L[ℝ] H) (Q : X →L[ℝ] H) (G : H →L[ℝ] H)
    (B : ℝ) (hB : 0 ≤ B) (hS : ‖S‖ ≤ B) (hQ : ‖Q‖ ≤ B) (hG : ‖G‖ ≤ B)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖quadraticIncrement S Q G u - quadraticIncrement S Q G v‖ ≤
      (4 * B ^ 2) * ‖u - v‖ := by
  have hlin : ‖Q u - Q v‖ ≤ B * ‖u - v‖ := by
    rw [← map_sub]
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hs : ‖S u u - S v v‖ ≤ 2 * B * ‖u - v‖ := by
    calc
      _ ≤ ‖S‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := norm_bilinear_diagonal_sub S u v
      _ ≤ B * (1 + 1) * ‖u - v‖ := by gcongr
      _ = _ := by ring
  have he : quadraticIncrement S Q G u - quadraticIncrement S Q G v =
      G ((2 : ℝ) • (Q u - Q v) + (S u u - S v v)) := by
    simp only [quadraticIncrement, map_add, map_sub, map_smul]
    module
  rw [he]
  calc
    _ ≤ ‖G‖ * ‖(2 : ℝ) • (Q u - Q v) + (S u u - S v v)‖ := G.le_opNorm _
    _ ≤ B * ‖(2 : ℝ) • (Q u - Q v) + (S u u - S v v)‖ :=
      mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ ≤ B * (‖(2 : ℝ) • (Q u - Q v)‖ + ‖S u u - S v v‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hB
    _ = B * (2 * ‖Q u - Q v‖ + ‖S u u - S v v‖) := by
      rw [norm_smul]
      norm_num
    _ ≤ B * (2 * (B * ‖u - v‖) + 2 * B * ‖u - v‖) := by gcongr
    _ = _ := by ring

theorem quadraticIncrement_norm_bound
    (S : X →L[ℝ] X →L[ℝ] H) (Q : X →L[ℝ] H) (G : H →L[ℝ] H)
    (B : ℝ) (hB : 0 ≤ B) (hS : ‖S‖ ≤ B) (hQ : ‖Q‖ ≤ B) (hG : ‖G‖ ≤ B)
    (u : X) (hu : ‖u‖ ≤ 1) :
    ‖quadraticIncrement S Q G u‖ ≤ (4 * B ^ 2) * ‖u‖ := by
  simpa only [quadraticIncrement_zero, sub_zero] using
    quadraticIncrement_lipschitz_bound S Q G B hB hS hQ hG u 0 hu (by simp)


end

end WeightedCalderon.Nonlinear
