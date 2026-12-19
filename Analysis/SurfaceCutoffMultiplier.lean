module

public import GeometricBoundaryData
public import Mathlib.MeasureTheory.Function.Holder

/-! Actual multiplication by a compact smooth real cutoff on physical
surface L2. Mathlib's Holder bilinear map supplies the bounded operator;
actual measurability and essential boundedness follow from continuity and
compact support. The formula is multiplication on the actual surface measure.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter
open scoped ENNReal
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}

def compactSurfaceCutoffLp (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Lp ℝ ∞ (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  (hχ.memLp_top_of_hasCompactSupport hχc (surfaceMeasure (D.carrier : Set (Space (m + 1))))).toLp χ

def compactSurfaceMultiplier (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1)))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (surfaceMeasure (D.carrier : Set (Space (m + 1)))) ∞ 2 2
    (compactSurfaceCutoffLp D χ hχ hχc)

theorem compactSurfaceMultiplier_apply_ae (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (F : Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1))))) :
    compactSurfaceMultiplier D χ hχ hχc F =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))]
      (fun x => χ x * F x) := by
  have hmult : compactSurfaceMultiplier D χ hχ hχc F =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))]
      (fun x => (compactSurfaceCutoffLp D χ hχ hχc x) * F x) := by
    exact (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (compactSurfaceCutoffLp D χ hχ hχc) F
  have hcoef := (hχ.memLp_top_of_hasCompactSupport hχc (surfaceMeasure (D.carrier : Set (Space (m + 1))))).coeFn_toLp
  filter_upwards [hmult, hcoef] with x hx hχx
  change compactSurfaceCutoffLp D χ hχ hχc x = χ x at hχx
  rwa [hχx] at hx

end WeightedCalderon.WeakProblem

end
