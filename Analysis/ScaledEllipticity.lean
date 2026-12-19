module

public import ScaledPrincipalEquation

/-! Actual scalar multiplication preserves the displayed matrix coercivity.
Author: Codex AI. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem aeUniformlyElliptic_pos_smul
    (a : Fin n → Fin n → DerivLp n ∞ Ω) {alpha : ℝ} (ha : AEUniformlyElliptic a alpha)
    {c : ℝ} (hc : 0 < c) : AEUniformlyElliptic (fun i j ↦ c • a i j) (c * alpha) := by
  refine ⟨mul_pos hc ha.1, ?_⟩
  filter_upwards [ha.2, ae_all_iff.2 (fun i : Fin n ↦ ae_all_iff.2 (fun j : Fin n ↦
    Lp.coeFn_smul c (a i j)))] with x hx hcoeff
  intro ξ
  have h := mul_le_mul_of_nonneg_left (hx ξ) hc.le
  simpa only [Finset.mul_sum, mul_assoc, hcoeff, Pi.smul_apply, smul_eq_mul] using h

end WeightedCalderon.Friedrichs
