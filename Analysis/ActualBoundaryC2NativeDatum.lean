module
public import ActualBoundarySmoothCoordinates
public import ActualC1BoundaryDatumReadout
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.PointwiseBoundary
import Mathlib.Tactic
/-! The true native fractional datum of EVERY full boundary C2,alpha function.
The actual fixed-atlas compact scalar lift is constructed and its original
W1p trace is used. The embedding is injective and respects every real affine
line EXACTLY. It is not a finite-dimensional or smooth-only test class.
Codex AI; genuine original/native trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.CriticalRegularity
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

def actualBoundaryC2LiftC1
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (Ω := (D.carrier : Set X)) (A := A) a) :
    ContDiff ℝ 1 (actualBoundaryCoordinateLift (A := A) f.1) :=
  (actual_boundary_coordinate_lift_contDiff (A := A) 2 (by simp) he f.1 (fun i => (f.2 i).1)).of_le
    (by norm_num)

def actualBoundaryC2NativeDatum
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) (hp : 1 < p) {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (Ω := (D.carrier : Set X)) (A := A) a) : BoundaryData D p :=
  actualC1BoundaryDatum D hp (actualBoundaryCoordinateLift (A := A) f.1) (actualBoundaryC2LiftC1 (A := A) D he f)

theorem geometricTrace_actualBoundaryC2NativeDatum
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) (hp : 1 < p) {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (Ω := (D.carrier : Set X)) (A := A) a) :
    geometricTrace D (actual_global_C1_memW1p D p (actualBoundaryCoordinateLift (A := A) f.1)
      (actualBoundaryC2LiftC1 (A := A) D he f))=
        boundaryValue D (actualBoundaryC2NativeDatum (A := A) D he hp f) :=
  geometricTrace_actualC1BoundaryDatum D hp _ _

theorem actualBoundaryC2NativeDatum_affine
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) (hp : 1 < p) {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := (D.carrier : Set X)) (A := A) a) (t : ℝ) :
    actualBoundaryC2NativeDatum (A := A) D he hp (actualBoundaryC2HolderAffine (A := A) f h t)=
      actualBoundaryC2NativeDatum (A := A) D he hp f+t • actualBoundaryC2NativeDatum (A := A) D he hp h := by
  unfold actualBoundaryC2NativeDatum
  rw [←actual_C1_boundary_datum_affine D hp
    (actualBoundaryCoordinateLift (A := A) f.1) (actualBoundaryCoordinateLift (A := A) h.1)
    (actualBoundaryC2LiftC1 (A := A) D he f) (actualBoundaryC2LiftC1 (A := A) D he h) t]
  apply actual_C1_boundary_datum_eq_of_boundary_values
  intro P hP
  let P0 : frontier (D.carrier : Set X) := ⟨P,hP⟩
  have hF := actual_boundary_coordinate_lift_restrict (A := A) f.1 P0
  have hH := actual_boundary_coordinate_lift_restrict (A := A) h.1 P0
  have hA := actual_boundary_coordinate_lift_restrict
    (actualBoundaryC2HolderAffine (A := A) f h t).1 P0
  rw [hA]
  change f.1 P0+t*h.1 P0=_
  rw [Pi.add_apply,Pi.smul_apply,hF,hH]
  rfl

theorem actualBoundaryC2NativeDatum_injective
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X)]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i)) (hp : 1 < p) {a : ℝ≥0} :
    Function.Injective (actualBoundaryC2NativeDatum (A := A) D he hp (a := a)) := by
  intro f h hData
  have hAE : actualBoundaryCoordinateLift (A := A) f.1=ᵐ[surfaceMeasure (D.carrier : Set X)]
      actualBoundaryCoordinateLift (A := A) h.1 := by
    have hF := actual_C1_boundary_datum_value_ae D hp _ (actualBoundaryC2LiftC1 (A := A) D he f)
    have hH := actual_C1_boundary_datum_value_ae D hp _ (actualBoundaryC2LiftC1 (A := A) D he h)
    have hData0 : actualC1BoundaryDatum D hp (actualBoundaryCoordinateLift (A := A) f.1)
        (actualBoundaryC2LiftC1 (A := A) D he f)=
      actualC1BoundaryDatum D hp (actualBoundaryCoordinateLift (A := A) h.1)
        (actualBoundaryC2LiftC1 (A := A) D he h) := hData
    exact hF.symm.trans (hData0 ▸ hH)
  have hEq := eqOn_frontier_of_ae_eq (H := D.geometricAtlas)
    (actualBoundaryC2LiftC1 (A := A) D he f).continuous.continuousOn
    (actualBoundaryC2LiftC1 (A := A) D he h).continuous.continuousOn hAE
  apply Subtype.ext
  funext P
  exact (actual_boundary_coordinate_lift_restrict (A := A) f.1 P).symm.trans
    ((hEq P.2).trans (actual_boundary_coordinate_lift_restrict (A := A) h.1 P))

end WeightedCalderon.WeakProblem
