module

public import NativeSobolevDensity

/-!
# Algebra of the actual scaled Sobolev row sum

Triangle inequalities, exact real scaling and lower-order control retain
all actual weak derivative rows, including the base. These elementary
lemmas are used in localization of the true L2 inverse.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n k m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem scaledGraphSum_nonneg {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 Ω) :
    0 ≤ scaledGraphSum h U :=
  Finset.sum_nonneg fun d _ ↦ mul_nonneg (pow_nonneg hh _) (norm_nonneg _)

theorem scaledGraphSum_add_le {h : ℝ} (hh : 0 ≤ h) (U V : WkpSpaceOn n k 2 Ω) :
    scaledGraphSum h (U + V) ≤ scaledGraphSum h U + scaledGraphSum h V := by
  unfold scaledGraphSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  change h ^ d.toList.length * ‖wkpCoordinateCLM d (U + V)‖ ≤ _
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hh _)

theorem scaledGraphSum_smul (h c : ℝ) (U : WkpSpaceOn n k 2 Ω) :
    scaledGraphSum h (c • U) = |c| * scaledGraphSum h U := by
  unfold scaledGraphSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change h ^ d.toList.length * ‖wkpCoordinateCLM d (c • U)‖ = _
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  simp only [wkpCoordinateCLM_apply]
  ring

theorem scaledGraphSum_coordinate_le {h : ℝ} (hh : 0 ≤ h)
    (U : WkpSpaceOn n k 2 Ω) (d : DerivIndex n k) :
    h ^ d.toList.length * ‖wkpCoordinateCLM d U‖ ≤ scaledGraphSum h U := by
  change h ^ d.toList.length * ‖wkpCoordinateCLM d U‖ ≤
    ∑ e : DerivIndex n k, h ^ e.toList.length * ‖wkpCoordinateCLM e U‖
  exact Finset.single_le_sum (fun e _ ↦ mul_nonneg (pow_nonneg hh e.toList.length)
    (norm_nonneg (wkpCoordinateCLM e U))) (Finset.mem_univ d)

theorem norm_base_le_scaledGraphSum {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 Ω) :
    ‖wkpBaseCoordinateCLM U‖ ≤ scaledGraphSum h U := by
  simpa only [baseIndex_toList, List.length_nil, pow_zero, one_mul,
    wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply] using
    scaledGraphSum_coordinate_le hh U (baseIndex n k)

theorem scaledGraphSum_lowerOrder_le {h : ℝ} (hh : 0 ≤ h) (hkm : k ≤ m)
    (U : WkpSpaceOn n m 2 Ω) :
    scaledGraphSum h (lowerOrderCLM hkm U) ≤
      (Fintype.card (DerivIndex n k) : ℝ) * scaledGraphSum h U := by
  unfold scaledGraphSum at ⊢
  calc
    (∑ d : DerivIndex n k, h ^ d.toList.length * ‖(lowerOrderCLM hkm U : WkpAmbientOn n k 2 Ω) d‖) ≤
        ∑ _d : DerivIndex n k, scaledGraphSum h U := by
      apply Finset.sum_le_sum
      intro d hd
      rw [lowerOrderCLM_apply, ← DerivIndex.castOrder_toList hkm d]
      exact scaledGraphSum_coordinate_le hh U (d.castOrder hkm)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, scaledGraphSum]

end WeightedCalderon.Friedrichs
