module

public import NativeScaledGraphAlgebra

/-!
# The localization induction preserves the actual 1/h inverse scale

This is the algebraic induction step after the true cutoff equation and
the actual finite-word norm estimates have been proved. Its hypotheses
are displayed one-step estimates and an exact equality of actual Sobolev
graphs. It is not by itself a source inverse theorem or an assumed solver.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n k : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem localized_scaled_inverse_step
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (P : WkpSpaceOn n (k + 2) 2 univ →L[ℝ] WkpSpaceOn n k 2 univ)
    (Q : WkpSpaceOn n k 2 univ →L[ℝ] WkpSpaceOn n k 2 univ)
    (R : WkpSpaceOn n (k + 1) 2 univ →L[ℝ] WkpSpaceOn n k 2 univ)
    (U : WkpSpaceOn n (k + 2) 2 univ) (V : WkpSpaceOn n (k + 1) 2 univ)
    (F : WkpSpaceOn n k 2 univ)
    (heq : P U = Q F + h • R V)
    (C A B D E : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hU : scaledGraphSum h U ≤ C * (scaledGraphSum h (P U) + ‖wkpBaseCoordinateCLM U‖))
    (hQ : scaledGraphSum h (Q F) ≤ A * scaledGraphSum h F)
    (hR : scaledGraphSum h (R V) ≤ B * scaledGraphSum h V)
    (hprev : scaledGraphSum h V ≤ D / h * scaledGraphSum h F)
    (hbase : ‖wkpBaseCoordinateCLM U‖ ≤ E / h * scaledGraphSum h F) :
    scaledGraphSum h U ≤ (C * (A + B * D + E)) / h * scaledGraphSum h F := by
  have hF : 0 ≤ scaledGraphSum h F := scaledGraphSum_nonneg hh.le F
  have hR' : h * scaledGraphSum h (R V) ≤ B * D * scaledGraphSum h F := by
    calc
      _ ≤ h * (B * scaledGraphSum h V) := mul_le_mul_of_nonneg_left hR hh.le
      _ ≤ h * (B * (D / h * scaledGraphSum h F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprev hB) hh.le
      _ = _ := by field_simp <;> ring
  have hP : scaledGraphSum h (P U) ≤ (A + B * D) * scaledGraphSum h F := by
    rw [heq]
    calc
      _ ≤ scaledGraphSum h (Q F) + scaledGraphSum h (h • R V) := scaledGraphSum_add_le hh.le _ _
      _ = scaledGraphSum h (Q F) + h * scaledGraphSum h (R V) := by rw [scaledGraphSum_smul, abs_of_pos hh]
      _ ≤ A * scaledGraphSum h F + B * D * scaledGraphSum h F := add_le_add hQ hR'
      _ = _ := by ring
  have hAB : 0 ≤ A + B * D := add_nonneg hA (mul_nonneg hB hD)
  have hdiv : A + B * D ≤ (A + B * D) / h := by
    apply (le_div_iff₀ hh).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hAB]
  calc
    _ ≤ C * ((A + B * D) * scaledGraphSum h F + E / h * scaledGraphSum h F) :=
      hU.trans (mul_le_mul_of_nonneg_left (add_le_add hP hbase) hC)
    _ ≤ C * ((A + B * D) / h * scaledGraphSum h F + E / h * scaledGraphSum h F) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hdiv hF) le_rfl) hC
    _ = _ := by field_simp <;> ring

end WeightedCalderon.Friedrichs
