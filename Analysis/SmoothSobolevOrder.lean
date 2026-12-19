module

public import HomogeneousDerivativeInterpolation
public import PDE.Spaces.Sobolev.Foundations.Representatives.Algebra
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.OrderRestriction

/-!
# Smooth graph order reduction and homogeneous interpolation at lower orders

The lower-order graph is literally the contraction of the higher-order graph,
with the same base function. Consequently a higher Sobolev norm can supply the
top budget in the homogeneous derivative estimate. This preserves the actual
L-infinity factor needed by the manuscript's product estimate.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k m : ℕ} [NeZero n]

theorem lowerOrder_smooth_graph (hkm : k ≤ m)
    (u : ℝ^n → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    lowerOrderCLM hkm (mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) u hu hc) =
      mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  change baseRepresentative
    (lowerOrderCLM hkm (mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) u hu hc)) =ᵐ[domainMeasure n univ]
      baseRepresentative (mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc)
  rw [baseRepresentative_lowerOrderCLM]
  have hm : baseRepresentative
      (mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) u hu hc) =ᵐ[domainMeasure n univ] u := by
    simpa only [baseRepresentative, baseIndex_toList, PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := m) (p := 2) (Ω := univ) u hu hc (baseIndex n m)
  have hk : baseRepresentative
      (mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc) =ᵐ[domainMeasure n univ] u := by
    simpa only [baseRepresentative, baseIndex_toList, PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := k) (p := 2) (Ω := univ) u hu hc (baseIndex n k)
  exact hm.trans hk.symm

theorem norm_smooth_graph_mono (hkm : k ≤ m)
    (u : ℝ^n → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ‖mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc‖ ≤
      ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) u hu hc‖ := by
  rw [← lowerOrder_smooth_graph hkm u hu hc]
  exact norm_lowerOrderCLM_apply_le hkm _

theorem exists_homogeneous_derivative_bound_of_le (hk : 0 < k) (hkm : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ^n → ℝ)
      (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
      (B H : ℝ), 0 < B → 0 < H → lpNorm u ∞ volume ≤ B →
      ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) u hu hc‖ ≤ H →
      ∀ α : List (Fin n), α.length ≤ k →
        lpNorm (PDE.iteratedPartialDeriv α u) (derivativeExponent k α.length) volume ≤
          C * B ^ (1 - (α.length : ℝ) / k) * H ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hbound⟩ := exists_homogeneous_smooth_derivative_bound (n := n) k hk
  refine ⟨C, hC, fun u hu hc B H hB hH hbase hgraph α hα => ?_⟩
  exact hbound u hu hc B H hB hH hbase
    ((norm_smooth_graph_mono hkm u hu hc).trans hgraph) α hα


end

end WeightedCalderon.Nonlinear
