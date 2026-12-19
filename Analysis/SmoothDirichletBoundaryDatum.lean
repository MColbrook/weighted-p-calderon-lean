module
public import OriginalVariationBackground
/-! Actual fractional baseline datum from the actual smooth Dirichlet lift.
The boundary Banach element is constructed by the proved genuine trace
operator. Every original weak solution with the same trace has this exact
geometric boundary value. No independently supplied fractional datum or
trace equality is needed in the final source variation assembly.
Codex AI; attributed native Sobolev/physical fractional trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def smoothDirichletBoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0) : BoundaryData D p :=
  letI := D.geometricAtlas
  BoundaryFractional.fractionalTraceOperator p hp
    (Nonlinear.memW1p_of_smooth_near_closure D p
      (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f0 hf0.contDiffOn).toAtlasSobolev

theorem smoothDirichletBoundaryDatum_actual_trace
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    geometricTrace D
      (Nonlinear.memW1p_of_smooth_near_closure D p
        (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f0 hf0.contDiffOn)=
      boundaryValue D (smoothDirichletBoundaryDatum D hp f0 hf0) := by
  letI := D.geometricAtlas
  exact (BoundaryFractional.physicalValue_fractionalTraceOperator p hp _).symm

theorem geometricTrace_eq_smoothDirichletBoundaryDatum_of_sameTrace
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hu : MemW1p D.carrier p u a)
    (ht : SameTrace D.carrier p u f0 a (gradient f0)) :
    geometricTrace D hu=boundaryValue D (smoothDirichletBoundaryDatum D hp f0 hf0) := by
  have hfMem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f0 hf0.contDiffOn
  exact ((geometricTrace_eq_iff_sameTrace D hu hfMem).mpr ht).trans
    (smoothDirichletBoundaryDatum_actual_trace D hp f0 hf0)

end WeightedCalderon.WeakProblem
