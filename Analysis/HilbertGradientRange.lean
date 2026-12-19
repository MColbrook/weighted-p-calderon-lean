module

public import HilbertGradientControl
public import HilbertBoundaryForm
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! A genuinely coercive bounded L2 tensor multiplier has closed range on
the actual H1-zero-trace gradients. Actual Poincare gives the inverse norm
bound, and Mathlib's complete anti-Lipschitz range theorem gives closedness.
Orthogonal projection then constructs the unique actual H1-zero-trace
affine energy minimizer with its actual variational Euler orthogonality.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev Topology InnerProductSpace
open SobolevSpace.GraphSpace

variable {m : ℕ}

def hilbertWeightedZeroGradient (D : SmoothBoundedDomain (m + 1))
    (T : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
      Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    H¹₀((D.carrier : Set (Space (m + 1)))) →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
  T.comp (wkpGradientCLM.comp (h10SubmoduleOn (n := m + 1)
    (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule.subtypeL)

theorem hilbertWeightedZeroGradient_closed_injective
    (D : SmoothBoundedDomain (m + 1))
    (T : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
      Lp (Space (m + 1)) 2 (domainMeasure D.carrier))
    (K : ℝ) (hK : 0 < K) (hT : ∀ b, ‖b‖ ≤ K * ‖T b‖) :
    IsClosed (Set.range (hilbertWeightedZeroGradient D T)) ∧
      Function.Injective (hilbertWeightedZeroGradient D T) := by
  obtain ⟨C, hC, hP⟩ := exists_H10_norm_le_gradient D
  let G := hilbertWeightedZeroGradient D T
  have hbound (U : H¹₀((D.carrier : Set (Space (m + 1))))) : ‖U‖ ≤ (C * K) * ‖G U‖ := by
    change ‖U‖ ≤ (C * K) * ‖T (wkpGradientCLM U.val)‖
    exact (hP U).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hT (wkpGradientCLM U.val)) hC.le)
  have hanti : AntilipschitzWith (⟨C * K, (mul_pos hC hK).le⟩ : NNReal) G := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro U V
    change dist U V ≤ (C * K) * dist (G U) (G V)
    simpa only [dist_eq_norm, ← map_sub] using hbound (U - V)
  exact ⟨hanti.isClosed_range G.uniformContinuous, hanti.injective⟩

def hilbertWeightedGradientRange
    (D : SmoothBoundedDomain (m + 1))
    (T : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
      Lp (Space (m + 1)) 2 (domainMeasure D.carrier))
    (K : ℝ) (hK : 0 < K) (hT : ∀ b, ‖b‖ ≤ K * ‖T b‖) :
    ClosedSubmodule ℝ (Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :=
  ⟨LinearMap.range (hilbertWeightedZeroGradient D T).toLinearMap,
    (hilbertWeightedZeroGradient_closed_injective D T K hK hT).1⟩

theorem exists_unique_hilbertWeighted_affine_minimizer
    (D : SmoothBoundedDomain (m + 1))
    (T : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
      Lp (Space (m + 1)) 2 (domainMeasure D.carrier))
    (K : ℝ) (hK : 0 < K) (hT : ∀ b, ‖b‖ ≤ K * ‖T b‖)
    (x : Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    ∃! U : H¹₀((D.carrier : Set (Space (m + 1)))),
      (∀ V, ‖x + hilbertWeightedZeroGradient D T U‖ ≤ ‖x + hilbertWeightedZeroGradient D T V‖) ∧
      ∀ W, ⟪x + hilbertWeightedZeroGradient D T U, hilbertWeightedZeroGradient D T W⟫_ℝ = 0 := by
  let G := hilbertWeightedZeroGradient D T
  obtain ⟨hclosed, hinj⟩ := hilbertWeightedZeroGradient_closed_injective D T K hK hT
  let M : ClosedSubmodule ℝ (Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :=
    ⟨LinearMap.range G.toLinearMap, hclosed⟩
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  let r := HilbertAffine.residualProjection M x
  have hmem : r - x ∈ LinearMap.range G.toLinearMap := HilbertAffine.residualProjection_mem M x
  obtain ⟨U, hU⟩ := hmem
  have hUx : x + G U = r := by
    change G U = r - x at hU
    rw [hU]
    abel
  have hmin (V : H¹₀((D.carrier : Set (Space (m + 1))))) : ‖r‖ ≤ ‖x + G V‖ := by
    apply (HilbertAffine.residualProjection_minimal M x (x + G V) ?_).1
    have hV : G V ∈ M := LinearMap.mem_range_self G.toLinearMap V
    simpa only [add_sub_cancel_left] using hV
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · intro V
    exact (congrArg norm hUx).le.trans (hmin V)
  · intro W
    change ⟪x + G U, G W⟫_ℝ = 0
    rw [hUx]
    change ⟪HilbertAffine.residualProjection M x, G W⟫_ℝ = 0
    rw [HilbertAffine.residualProjection_formula]
    exact Submodule.starProjection_inner_eq_zero x (G W) (LinearMap.mem_range_self G.toLinearMap W)
  · intro V hV
    have hnorm : ‖x + G V‖ = ‖r‖ := le_antisymm
      ((hV.1 U).trans (congrArg norm hUx).le) (hmin V)
    have hVmem : x + G V - x ∈ M := by
      have hm : G V ∈ M := LinearMap.mem_range_self G.toLinearMap V
      have heq : x + G V - x = G V := by abel
      exact heq.symm ▸ hm
    have heq : x + G V = r := (HilbertAffine.residualProjection_minimal M x (x + G V) hVmem).2.mp hnorm
    exact hinj (add_left_cancel (heq.trans hUx.symm))

end WeightedCalderon.WeakProblem

end
