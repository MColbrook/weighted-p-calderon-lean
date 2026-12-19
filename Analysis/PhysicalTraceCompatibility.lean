module

public import PhysicalLowerDirection
public import CrossExponentTrace

/-! Actual compatibility of the physical localized boundary direction at p<2
with the literal H1/2 surface value. All equal-exponent transports preserve
the actual representatives by equality elimination. Cross-exponent trace
compatibility is the separately proved density/kernel theorem. -/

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

theorem realLpExponentCast_coe {X : Type*} [MeasurableSpace X] (μ : Measure X) {P Q : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q) (f : Lp ℝ P μ) :
    (realLpExponentCast μ hPQ f : X → ℝ) = (f : X → ℝ) := by
  subst Q
  rfl

theorem lowerExponent_cast_input {n k : ℕ} (Ω : Set (Space n)) {P Q R : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] [Fact (1 ≤ R)]
    [IsFiniteMeasure (volume.restrict Ω)]
    (hPQ : P = Q) (hRP : R ≤ P) (hRQ : R ≤ Q) (U : WkpSpaceOn n k P Ω) :
    lowerExponentOfFiniteMeasureCLM hRP U =
      lowerExponentOfFiniteMeasureCLM hRQ (sobolevExponentCast Ω hPQ U) := by
  subst Q
  rfl

theorem physicalBoundaryDirectionLp_value_ae
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    (boundaryValue D (physicalBoundaryDirectionLp D hp hp2 χ hχ hχc F) : Space (m + 1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))]
        (physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc F) : Space (m + 1) → ℝ) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let U := physicalCutoffHilbertLifting D χ hχ hχc F
  let htwo : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
  let U₂ := sobolevExponentCast (D.carrier : Set (Space (m + 1))) htwo U
  have hinput : physicalLowerCutoffLift D hp2 χ hχ hχc F =
      lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hp2.le) U₂ :=
    lowerExponent_cast_input (D.carrier : Set (Space (m + 1))) htwo
      (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le)
      (ENNReal.ofReal_le_ofReal hp2.le) U
  have hcompat := CrossExponentTrace.traceLp_lowerExponent_ae (p := p) (q := (2 : ℝ))
    (ENNReal.ofReal_le_ofReal hp2.le) U₂
  have hpvalue : boundaryValue D (physicalBoundaryDirectionLp D hp hp2 χ hχ hχc F) =
      traceLp p (physicalLowerCutoffLift D hp2 χ hχ hχc F) :=
    BoundaryFractional.physicalValue_fractionalTraceOperator p hp _
  have htwoValue : (physicalTraceTwo D U : Space (m + 1) → ℝ) =
      (traceLp (2 : ℝ) U₂ : Space (m + 1) → ℝ) :=
    realLpExponentCast_coe _ htwo.symm (traceLp (2 : ℝ) U₂)
  have htwoBoundary := physicalBoundaryValueTwo_fractionalTraceTwo D U
  have hcompat' : (traceLp p (physicalLowerCutoffLift D hp2 χ hχ hχc F) : Space (m + 1) → ℝ)
      =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))] (traceLp (2 : ℝ) U₂ : Space (m + 1) → ℝ) := by
    rw [hinput]
    exact hcompat
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ (ENNReal.ofReal p)
    (surfaceMeasure (D.carrier : Set (Space (m + 1)))) => (f : Space (m + 1) → ℝ)) hpvalue)).trans
      (hcompat'.trans (EventuallyEq.of_eq
        ((congrArg (fun f : Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1)))) =>
          (f : Space (m + 1) → ℝ)) htwoBoundary).trans htwoValue).symm))

end WeightedCalderon.WeakProblem

end
