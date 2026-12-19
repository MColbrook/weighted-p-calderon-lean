module

public import SuperquadraticPhysicalDNVariation
public import PhysicalTraceCompatibility

/-! The genuine physical H1/2 embedding of higher-exponent nonlinear boundary
data preserves the same surface function almost everywhere. This is proved
by actual cross-exponent trace compatibility, not inferred from the name of
the boundary space or assumed as a property of a representative. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem lowerExponent_cast_output {n k : ℕ} (Ω : Set (Space n)) {P Q R : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] [Fact (1 ≤ R)]
    [IsFiniteMeasure (volume.restrict Ω)]
    (hPQ : P = Q) (hPR : P ≤ R) (hQR : Q ≤ R) (U : WkpSpaceOn n k R Ω) :
    sobolevExponentCast Ω hPQ (lowerExponentOfFiniteMeasureCLM hPR U) =
      lowerExponentOfFiniteMeasureCLM hQR U := by
  subst Q
  rfl

theorem physicalHigherBoundaryEmbedding_value_ae
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) (H : BoundaryData D p) :
    (physicalBoundaryValueTwo D (physicalHigherBoundaryEmbedding D hp H) : Space (m + 1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))] (boundaryValue D H : Space (m + 1) → ℝ) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let U := boundaryLifting D (lt_trans (by norm_num) hp) H
  let U₂ := physicalHigherHilbertLift D hp H
  let htwo : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
  let Ureal := sobolevExponentCast (D.carrier : Set (Space (m + 1))) htwo U₂
  have houtput : Ureal = lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hp.le) U :=
    lowerExponent_cast_output (D.carrier : Set (Space (m + 1))) htwo
      (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.le)
      (ENNReal.ofReal_le_ofReal hp.le) U
  have hcompat : (traceLp (2 : ℝ) Ureal : Space (m + 1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))] (traceLp p U : Space (m + 1) → ℝ) := by
    rw [houtput]
    exact CrossExponentTrace.traceLp_lowerExponent_ae (p := (2 : ℝ)) (q := p)
      (ENNReal.ofReal_le_ofReal hp.le) U
  have hpvalue : traceLp p U = boundaryValue D H :=
    BoundaryFractional.trace_lift p (lt_trans (by norm_num) hp) H
  have htwoValue : (physicalTraceTwo D U₂ : Space (m + 1) → ℝ) =
      (traceLp (2 : ℝ) Ureal : Space (m + 1) → ℝ) :=
    realLpExponentCast_coe _ htwo.symm (traceLp (2 : ℝ) Ureal)
  have htwoBoundary := physicalBoundaryValueTwo_fractionalTraceTwo D U₂
  exact (EventuallyEq.of_eq ((congrArg (fun f : Lp ℝ 2
    (surfaceMeasure (D.carrier : Set (Space (m + 1)))) => (f : Space (m + 1) → ℝ)) htwoBoundary).trans htwoValue)).trans
      (hcompat.trans (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ (ENNReal.ofReal p)
        (surfaceMeasure (D.carrier : Set (Space (m + 1)))) => (f : Space (m + 1) → ℝ)) hpvalue)))

end WeightedCalderon.WeakProblem

end
