module
public import ActualC1BoundaryDatum
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ContinuousRepresentative
import Mathlib.Tactic
/-! Actual surface-value readout and linearity of the genuine native datum
of a C1 scalar. Equality is in the FULL actual fractional boundary space,
proved by its injective physical Lp value map and real trace agreement.
No boundary point value of an Lp class is assumed.
Codex AI; PDEAtlas continuous trace theorem reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "X" => Space (m+1)

theorem actual_C1_boundary_datum_value_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F : X → ℝ) (hF : ContDiff ℝ 1 F) :
    ((boundaryValue D (actualC1BoundaryDatum D hp F hF)) : X → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set X)] F := by
  letI := D.geometricAtlas
  let hMem := actual_global_C1_memW1p D p F hF
  have hBase : baseRepresentative hMem.toAtlasSobolev=ᵐ[domainMeasure D.carrier] F := by
    simpa only [baseRepresentative,wkpCoordinateCLM_apply] using hMem.toAtlasSobolev_value_ae
  obtain ⟨P⟩ := SobolevSpace.Approximation.UpToBoundary.exists_inwardPartition
    D.carrier.isOpen D.bounded
      (SobolevSpace.Boundary.hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  have hTrace := SobolevSpace.Trace.C1.traceLp_eq_ae_of_continuousOn
    P p hMem.toAtlasSobolev hF.continuous.continuousOn hBase
  rw [←geometricTrace_actualC1BoundaryDatum D hp F hF]
  exact hTrace

theorem actual_C1_boundary_datum_eq_of_boundary_values
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F H : X → ℝ) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H)
    (hEq : EqOn F H (frontier (D.carrier : Set X))) :
    actualC1BoundaryDatum D hp F hF=actualC1BoundaryDatum D hp H hH := by
  apply boundaryValue_injective D
  apply Lp.ext
  filter_upwards [actual_C1_boundary_datum_value_ae D hp F hF,
    actual_C1_boundary_datum_value_ae D hp H hH,
    ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m) isClosed_frontier.measurableSet]
    with x hfx hhx hx
  exact hfx.trans ((hEq hx).trans hhx.symm)

theorem actual_C1_boundary_datum_affine
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F H : X → ℝ) (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 1 H) (t : ℝ) :
    actualC1BoundaryDatum D hp (F+t • H) (hF.add (hH.const_smul t))=
      actualC1BoundaryDatum D hp F hF+t • actualC1BoundaryDatum D hp H hH := by
  apply boundaryValue_injective D
  rw [map_add,map_smul]
  apply Lp.ext
  filter_upwards [
    actual_C1_boundary_datum_value_ae D hp (F+t • H) (hF.add (hH.const_smul t)),
    actual_C1_boundary_datum_value_ae D hp F hF,
    actual_C1_boundary_datum_value_ae D hp H hH,
    Lp.coeFn_add (boundaryValue D (actualC1BoundaryDatum D hp F hF))
      (t • boundaryValue D (actualC1BoundaryDatum D hp H hH)),
    Lp.coeFn_smul t (boundaryValue D (actualC1BoundaryDatum D hp H hH))]
    with x hax hfx hhx hadd hsmul
  rw [hax,hadd]
  change F x+t*H x=_
  rw [Pi.add_apply,hsmul,Pi.smul_apply,hfx,hhx]
  rfl

end WeightedCalderon.WeakProblem
