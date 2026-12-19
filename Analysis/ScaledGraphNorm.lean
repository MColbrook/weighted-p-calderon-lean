module

public import ScaledH2Estimate
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import SemiclassicalSobolev

/-!
# Actual scaled Sobolev graph norm from separate derivative orders

Keeping the base and first-derivative bounds is necessary: h² times an
ordinary H2 norm alone does not give the full semiclassical norm. Weak
uniqueness identifies the low-order rows of the improved representative,
and the genuine high-order bound controls the remaining rows.
Author: Codex AI. Weak uniqueness and graph calculus
reuse PDEAtlas Team and Mathlib, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n k : ℕ} {N V : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def scaledGraphSum (h : ℝ) (W : WkpSpaceOn n k 2 V) : ℝ :=
  ∑ d : DerivIndex n k, h ^ d.toList.length * ‖(W : WkpAmbientOn n k 2 V) d‖

theorem scaledGraphSum_univ_eq (h : ℝ) (W : WkpSpaceOn n k 2 univ) :
    scaledGraphSum h W = WeightedCalderon.Semiclassical.scaledDerivativeSum h W := rfl

theorem scaledGraphSum_h2_bound_of_base_ae
    (hV : IsOpen V) (hVN : V ⊆ N) (h : ℝ) (hh : 0 ≤ h)
    (W : WkpSpaceOn n 2 2 V) (u : H¹(N))
    (hbase : baseRepresentative W =ᵐ[domainMeasure n V] baseRepresentative u)
    (R M H : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hu0 : ‖wkpBaseCoordinateCLM u‖ ≤ R) (hu1 : h * ‖u‖ ≤ M) (hW2 : h ^ 2 * ‖W‖ ≤ H) :
    scaledGraphSum h W ≤ (Fintype.card (DerivIndex n 2) : ℝ) * (R + M + H) := by
  let uV := restrictCLM hV.measurableSet hVN u
  let W₁ := lowerOrderCLM (show 1 ≤ 2 by decide) W
  have hW₁ : W₁ = uV := by
    apply wkpBaseCoordinateCLM_injective hV
    change wkpBaseCoordinateCLM (lowerOrderCLM (show 1 ≤ 2 by decide) W) =
      wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVN u)
    rw [wkpBaseCoordinateCLM_lowerOrderCLM, wkpBaseCoordinateCLM_restrictCLM]
    apply Lp.ext
    exact hbase.trans (restrictDerivLp_apply_ae hVN (wkpBaseCoordinateCLM u)).symm
  have hbaseEq : (W : WkpAmbientOn n 2 2 V) (baseIndex n 2) =
      restrictDerivLp hVN (wkpBaseCoordinateCLM u) := by
    apply Lp.ext
    exact hbase.trans (restrictDerivLp_apply_ae hVN (wkpBaseCoordinateCLM u)).symm
  have hbaseNorm : ‖(W : WkpAmbientOn n 2 2 V) (baseIndex n 2)‖ ≤ R := by
    rw [hbaseEq]
    exact (norm_restrictDerivLp_le hVN _).trans hu0
  have hfirstNorm (i : Fin n) :
      h * ‖(W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by decide) i)‖ ≤ M := by
    have heq : (W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by decide) i) =
        (W₁ : WkpAmbientOn n 1 2 V) (singleDerivIndex n i) := by
      simp only [W₁, lowerOrderCLM_apply, DerivIndex.castOrder_singleDerivIndex]
    rw [heq, hW₁]
    exact (mul_le_mul_of_nonneg_left
      ((wkpCoordinateCLM_norm_le (singleDerivIndex n i) uV).trans
        (norm_restrictCLM_apply_le hV.measurableSet hVN u)) hh).trans hu1
  have hcoord (d : DerivIndex n 2) :
      h ^ d.toList.length * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ R + M + H := by
    refine DerivIndex.inductionOnOrderTwo
      (fun d ↦ h ^ d.toList.length * ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ R + M + H) ?_ ?_ ?_ d
    · simpa only [baseIndex_toList, List.length_nil, pow_zero, one_mul] using
        hbaseNorm.trans (by linarith)
    · intro i
      simpa only [firstDerivIndex_toList, List.length_singleton, pow_one] using
        (hfirstNorm i).trans (by linarith)
    · intro d i j hdk
      rw [hdk]
      simp only [List.length_cons, List.length_nil, Nat.zero_add]
      exact ((mul_le_mul_of_nonneg_left (wkpCoordinateCLM_norm_le d W) (sq_nonneg h)).trans hW2).trans (by linarith)
  unfold scaledGraphSum
  exact (Finset.sum_le_sum fun d _ ↦ hcoord d).trans_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

end WeightedCalderon.Friedrichs
