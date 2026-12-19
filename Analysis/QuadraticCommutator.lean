module

public import Mathlib

/-! Exact quadratic commutator algebra, with explicit commutation hypotheses.
The actual differential product rules and PDE estimates are separate. -/

@[expose] public section

namespace WeightedCalderon.CommutatorEnergy

variable {R : Type*} [Ring R]

theorem quadratic_commutator (d m b a c : R)
    (ha : ∀ z : R, Commute a z) (hc : ∀ z : R, Commute c z)
    (hdm : d * m = m * d - a) (hbm : Commute b m) (hbd : Commute b d) :
    (d ^ 2 + m ^ 2 + b - c) * (2 * m * d - a) -
        (2 * m * d - a) * (d ^ 2 + m ^ 2 + b - c) =
      -4 * a * d ^ 2 + 4 * a * m ^ 2 := by
  have hdz (z : R) : d * (m * z) = m * (d * z) - a * z := by
    rw [← mul_assoc, hdm]
    noncomm_ring
  have haz (z w : R) : z * (a * w) = a * (z * w) := by
    rw [← mul_assoc, (ha z).symm.eq, mul_assoc]
  have hbmd : b * (m * d) = (m * d) * b := (hbm.mul_right hbd).eq
  have hcmd : c * (m * d) = (m * d) * c := (hc (m * d)).eq
  noncomm_ring [hdz, hdm, haz, (ha d).symm.eq, (ha m).symm.eq,
    (ha b).symm.eq, (ha c).symm.eq, hbmd, hcmd]

end WeightedCalderon.CommutatorEnergy
