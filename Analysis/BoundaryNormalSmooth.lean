module

public import BoundaryNormalFlux

/-! Genuine smooth conormal and unit-normal fields on an actual smooth
flattening chart. The normal is the actual Riesz conormal normalization,
and its nonvanishing is proved from the true chart inverse. No smooth
normal field or preferred extension is supplied as an input.
Author: Codex AI; Mathlib calculus and the attributed
actual chart inverse/conormal proofs are reused. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem contDiff_actualChartConormal {n : ℕ} [NeZero n]
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (i : Fin n) :
    ContDiff ℝ ∞ (actualChartConormal e i) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  have hL : ContDiff ℝ ∞ (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x)) :=
    contDiff_const.clm_comp hd
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.contDiff.comp hL

 theorem contDiffOn_actualChartOutwardUnitNormal {n : ℕ} [NeZero n]
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n) :
    ContDiffOn ℝ ∞ (actualChartOutwardUnitNormal e i) e.source := by
  intro x hx
  have hc := (contDiff_actualChartConormal e he i).contDiffAt (x := x)
  have hn := (contDiffAt_norm ℝ (actualChartConormal_ne_zero e he hei i x hx)).comp x hc
  exact ((hn.inv (norm_ne_zero_iff.mpr (actualChartConormal_ne_zero e he hei i x hx))).neg.smul hc).contDiffWithinAt

end WeightedCalderon.ConductivityMetric
