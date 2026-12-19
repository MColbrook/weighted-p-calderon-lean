module

public import CoefficientProductSupport
public import HomogeneousDerivativeInterpolation

/-! # Actual classical rows of any Sobolev graph with the same smooth base -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n m : ℕ} [NeZero n]

theorem smooth_sobolev_graph_eq_of_base_ae
    (f : ℝ^n → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (U : WkpSpaceOn n m 2 univ)
    (hbase : (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume] f) :
    U = mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hc := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  have hcanon : (wkpBaseCoordinateCLM
      (mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hc) : ℝ^n → ℝ)
      =ᵐ[volume] f := by
    simpa only [domainMeasure, Measure.restrict_univ, baseIndex_toList,
      PDE.iteratedPartialDeriv] using!
      mkWkpSpaceOnOfContDiff_apply_ae (k := m) (p := 2) (Ω := univ) f hf hc (baseIndex n m)
  simpa only [domainMeasure, Measure.restrict_univ] using hbase.trans hcanon.symm

theorem lpNorm_smooth_row_le_actual_sobolev_graph_norm
    (f : ℝ^n → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (U : WkpSpaceOn n m 2 univ)
    (hbase : (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume] f)
    (α : List (Fin n)) (hα : α.length ≤ m) :
    lpNorm (PDE.iteratedPartialDeriv α f) 2 volume ≤ ‖U‖ := by
  rw [smooth_sobolev_graph_eq_of_base_ae f hf hc U hbase]
  exact lpNorm_iteratedPartialDeriv_le_actual_smoothGraph hf hc α hα


end

end WeightedCalderon.Nonlinear
