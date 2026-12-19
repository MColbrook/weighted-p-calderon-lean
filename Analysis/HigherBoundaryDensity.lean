module

public import HigherTraceCompatibility
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Core

/-! The genuine higher-exponent physical trace embedding has dense range
in the physical H12 boundary graph. The proof uses the same actual compact
smooth ambient tests at both exponents, the attributed actual H1 density,
physical trace/lift surjectivity, and actual AE surface compatibility.
No boundary density or trace identification is an assumed field.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalHigherBoundaryEmbedding_globalTest
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    let _ := D.geometricAtlas
    physicalHigherBoundaryEmbedding D hp
      (BoundaryFractional.fractionalTraceOperator (Ω := (D.carrier : Set (Space (m + 1)))) p
        (lt_trans (by norm_num) hp) (globalTestFunctionToDomainW1pLinear (ENNReal.ofReal p) φ)) =
      physicalFractionalTraceTwo D (globalTestFunctionToDomainW1pLinear (2 : ENNReal) φ) := by
  let _ := D.geometricAtlas
  let H := BoundaryFractional.fractionalTraceOperator (Ω := (D.carrier : Set (Space (m + 1)))) p
    (lt_trans (by norm_num) hp) (globalTestFunctionToDomainW1pLinear (ENNReal.ofReal p) φ)
  have htrace : boundaryValue D H = globalTestFunctionBoundaryLpLinear (ENNReal.ofReal p) φ := by
    change BoundaryFractional.physicalValue p H = _
    rw [BoundaryFractional.physicalValue_fractionalTraceOperator, traceLp_classical]
  have hleft := (physicalHigherBoundaryEmbedding_value_ae D hp H).trans
    ((EventuallyEq.of_eq (congrArg (fun f : Lp ℝ (ENNReal.ofReal p)
      (surfaceMeasure (D.carrier : Set (Space (m + 1)))) => (f : Space (m + 1) → ℝ)) htrace)).trans
      (globalTestFunctionBoundaryLpLinear_apply_ae (ENNReal.ofReal p) φ))
  have hright : physicalBoundaryValueTwo D
      (physicalFractionalTraceTwo D (globalTestFunctionToDomainW1pLinear (2 : ENNReal) φ)) =
        globalTestFunctionBoundaryLpLinear (2 : ENNReal) φ := by
    rw [physicalBoundaryValueTwo_fractionalTraceTwo, physicalTraceTwo_classical]
  apply physicalBoundaryValueTwo_injective D
  apply Lp.ext
  exact hleft.trans ((EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2
    (surfaceMeasure (D.carrier : Set (Space (m + 1)))) => (f : Space (m + 1) → ℝ)) hright)).trans
      (globalTestFunctionBoundaryLpLinear_apply_ae (2 : ENNReal) φ)).symm

theorem denseRange_physicalHigherBoundaryEmbedding
    (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) :
    DenseRange (physicalHigherBoundaryEmbedding D hp) := by
  let _ := D.geometricAtlas
  let I := physicalHigherBoundaryEmbedding D hp
  let T := physicalFractionalTraceTwo D
  have hdense := denseRange_globalTestFunctionToDomainW1pLinear
    (m := m) (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (by norm_num)
  have hclosed : IsClosed (T ⁻¹' closure (Set.range I)) := isClosed_closure.preimage T.continuous
  have hsub : Set.range (globalTestFunctionToDomainW1pLinear
      (m := m) (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal)) ⊆
      T ⁻¹' closure (Set.range I) := by
    rintro U ⟨φ, rfl⟩
    apply subset_closure
    exact ⟨BoundaryFractional.fractionalTraceOperator p (lt_trans (by norm_num) hp)
      (globalTestFunctionToDomainW1pLinear (ENNReal.ofReal p) φ),
      physicalHigherBoundaryEmbedding_globalTest D hp φ⟩
  have hcl := closure_minimal hsub hclosed
  intro F
  have hF := hcl (hdense (physicalHilbertLifting D F))
  change T (physicalHilbertLifting D F) ∈ closure (Set.range I) at hF
  rwa [physicalFractionalTraceTwo_lifting] at hF

end WeightedCalderon.WeakProblem

end
