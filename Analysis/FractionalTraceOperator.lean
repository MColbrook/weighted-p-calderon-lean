module

public import PhysicalCutoffTrace
public import PDE.Analysis.Normed.Operator.InjectiveLift

/-!
# Actual bounded trace into the physical fractional boundary graph

The geometric trace range is the genuine Gagliardo boundary space. The
proved injective physical-value map and the closed graph theorem therefore
construct its unique bounded fractional trace. This also constructs a
bounded multiplier by the same real compact smooth cutoff directly on the
physical H^(1/2) space, with its exact surface multiplication formula.

Reused closed-graph lifting: PDEAtlas Team, Apache-2.0, immutable source
5667695a5658fd715b2b0066e961f33fe056b258, rechecked at the pinned Lean version.
The physical Gagliardo graph and trace range are the proved constructions in
BoundaryFractional and GeometricDirichlet, not assumed range properties.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.BoundaryFractional

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1

variable {m : ℕ} {Ω : Set (Euclidean (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) Ω]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_fractionalTraceOperator (hp : 1 < p) :
    ∃ T : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) Ω →L[ℝ] Space (Ω := Ω) p,
      (physicalValue p).comp T = traceLp (Ω := Ω) p := by
  apply ContinuousLinearMap.exists_lift_of_injective (physicalValue p) (traceLp (Ω := Ω) p)
    (physicalValue_injective p)
  intro U
  apply (mem_range_physicalValue_iff p _).mpr
  exact (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp _).mp ⟨U, rfl⟩

/-- The unique genuine bounded fractional trace, fixed by its physical value. -/
def fractionalTraceOperator (hp : 1 < p) :
    WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) Ω →L[ℝ] Space (Ω := Ω) p :=
  Classical.choose (exists_fractionalTraceOperator (Ω := Ω) p hp)

theorem physicalValue_fractionalTraceOperator (hp : 1 < p)
    (U : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) Ω) :
    physicalValue p (fractionalTraceOperator p hp U) = traceLp p U :=
  congrArg (fun T => T U) (Classical.choose_spec (exists_fractionalTraceOperator (Ω := Ω) p hp))

end WeightedCalderon.BoundaryFractional

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem realLpExponentCast_injective {X : Type*} [MeasurableSpace X] (μ : Measure X) {P Q : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q) :
    Function.Injective (realLpExponentCast μ hPQ) := by
  subst Q
  exact Function.injective_id

theorem physicalBoundaryValueTwo_injective (D : SmoothBoundedDomain (m + 1)) :
    Function.Injective (physicalBoundaryValueTwo D) :=
  (realLpExponentCast_injective _ _).comp (boundaryValue_injective D)

def physicalFractionalTraceTwo (D : SmoothBoundedDomain (m + 1)) :
    H¹((D.carrier : Set (Space (m + 1)))) →L[ℝ] BoundaryData D 2 :=
  let _ := D.geometricAtlas
  (BoundaryFractional.fractionalTraceOperator 2 (by norm_num)).comp
    (sobolevExponentCast (D.carrier : Set (Space (m + 1)))
      (by norm_num : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ)))

theorem physicalBoundaryValueTwo_fractionalTraceTwo (D : SmoothBoundedDomain (m + 1))
    (U : H¹((D.carrier : Set (Space (m + 1))))) :
    physicalBoundaryValueTwo D (physicalFractionalTraceTwo D U) = physicalTraceTwo D U := by
  let _ := D.geometricAtlas
  unfold physicalFractionalTraceTwo physicalBoundaryValueTwo physicalTraceTwo boundaryValue
  simp only [ContinuousLinearMap.comp_apply, BoundaryFractional.physicalValue_fractionalTraceOperator]

theorem physicalFractionalTraceTwo_lifting (D : SmoothBoundedDomain (m + 1))
    (F : BoundaryData D 2) : physicalFractionalTraceTwo D (physicalHilbertLifting D F) = F := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalBoundaryValueTwo_fractionalTraceTwo, physicalTraceTwo_lifting]

/-- Actual bounded multiplication by χ on the genuine physical H^(1/2) space. -/
def physicalBoundaryCutoff (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] BoundaryData D 2 :=
  (physicalFractionalTraceTwo D).comp (physicalCutoffHilbertLifting D χ hχ hχc)

theorem physicalBoundaryCutoff_value (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc F) =
      compactSurfaceMultiplier D χ hχ.continuous hχc (physicalBoundaryValueTwo D F) := by
  unfold physicalBoundaryCutoff
  rw [ContinuousLinearMap.comp_apply, physicalBoundaryValueTwo_fractionalTraceTwo,
    physicalCutoffHilbertLifting_trace]

end WeightedCalderon.WeakProblem

end
