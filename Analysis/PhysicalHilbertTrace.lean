module

public import PhysicalHilbertLifting
public import SurfaceCutoffMultiplier

/-! The genuine physical H1 trace at the literal ENNReal exponent 2.
The casts transport proved equal exponents only; their identities are proved
by equality elimination. The trace and boundary lift are the actual proved
physical Sobolev maps. No trace compatibility is an assumed field. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def realLpExponentCast {X : Type*} [MeasurableSpace X] (μ : Measure X) {P Q : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q) : Lp ℝ P μ →L[ℝ] Lp ℝ Q μ := by
  subst Q
  exact ContinuousLinearMap.id ℝ _

theorem sobolevExponentCast_inverse_apply {n k : ℕ} (Ω : Set (Space n)) {P Q : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q) (U : WkpSpaceOn n k P Ω) :
    sobolevExponentCast Ω hPQ.symm (sobolevExponentCast Ω hPQ U) = U := by
  subst Q
  rfl

theorem sobolevExponentCast_globalTest {Ω : Set (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) Ω]
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    sobolevExponentCast Ω hPQ (globalTestFunctionToDomainW1pLinear (Ω := Ω) P φ) =
      globalTestFunctionToDomainW1pLinear (Ω := Ω) Q φ := by
  subst Q
  rfl

theorem realLpExponentCast_globalBoundaryTest {Ω : Set (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) Ω]
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    realLpExponentCast (surfaceMeasure Ω) hPQ (globalTestFunctionBoundaryLpLinear (Ω := Ω) P φ) =
      globalTestFunctionBoundaryLpLinear (Ω := Ω) Q φ := by
  subst Q
  rfl

def physicalTraceTwo (D : SmoothBoundedDomain (m + 1)) :
    WkpSpaceOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1))) →L[ℝ]
      Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  let _ := D.geometricAtlas
  let htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  (realLpExponentCast (surfaceMeasure (D.carrier : Set (Space (m + 1)))) htwo).comp
    ((SobolevSpace.Trace.C1.traceLp (Ω := (D.carrier : Set (Space (m + 1)))) 2).comp
      (sobolevExponentCast (D.carrier : Set (Space (m + 1))) htwo.symm))

def physicalBoundaryValueTwo (D : SmoothBoundedDomain (m + 1)) :
    BoundaryData D 2 →L[ℝ] Lp ℝ 2 (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  (realLpExponentCast (surfaceMeasure (D.carrier : Set (Space (m + 1))))
    (by norm_num : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal))).comp (boundaryValue (p := 2) D)

theorem physicalTraceTwo_classical (D : SmoothBoundedDomain (m + 1))
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    let _ := D.geometricAtlas
    physicalTraceTwo D (globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ) =
      globalTestFunctionBoundaryLpLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) φ := by
  let _ := D.geometricAtlas
  unfold physicalTraceTwo
  simp only [ContinuousLinearMap.comp_apply]
  rw [sobolevExponentCast_globalTest, traceLp_classical, realLpExponentCast_globalBoundaryTest]

set_option backward.isDefEq.respectTransparency false in
theorem physicalTraceTwo_lifting (D : SmoothBoundedDomain (m + 1)) (F : BoundaryData D 2) :
    physicalTraceTwo D (physicalHilbertLifting D F) = physicalBoundaryValueTwo D F := by
  let _ := D.geometricAtlas
  unfold physicalTraceTwo physicalHilbertLifting physicalBoundaryValueTwo
  simp only [ContinuousLinearMap.comp_apply]
  rw [sobolevExponentCast_inverse_apply]
  have htrace : SobolevSpace.Trace.C1.traceLp (Ω := (D.carrier : Set (Space (m + 1)))) 2
      (boundaryLifting D (p := 2) (by norm_num) F) = boundaryValue (p := 2) D F :=
    BoundaryFractional.trace_lift 2 (by norm_num) F
  rw [htrace]

end WeightedCalderon.WeakProblem

end
