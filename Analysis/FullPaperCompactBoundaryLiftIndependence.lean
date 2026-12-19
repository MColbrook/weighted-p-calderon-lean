module
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperWeakDNSourceBridge
/-! Every compact smooth lift of the same intrinsic frontier function has the
SAME original boundary datum. This also replaces a compact lift in an arbitrary
rough Sobolev same-trace condition, with no additional trace premise. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem original_compact_boundary_value_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))) :
    (boundaryValue (toSourceDomain D)
      (originalSmoothBoundaryDatum (toSourceDomain D) hp φ.toFun φ.contDiff) :
        Space (m+1) → ℝ) =ᵐ[boundarySurfaceMeasure D]φ.toFun := by
  let Ds := toSourceDomain D
  letI := Ds.geometricAtlas
  have he : boundaryValue Ds (originalSmoothBoundaryDatum Ds hp φ.toFun φ.contDiff)=
      globalTestFunctionBoundaryLpLinear (Ω := (Ds.carrier : Set (Space (m+1))))
        (ENNReal.ofReal p) ⟨φ,subset_univ _⟩ := by
    rw [originalSmoothBoundaryDatum_compact_eq_fractional_globalTest]
    change BoundaryFractional.physicalValue p _=_
    rw [BoundaryFractional.physicalValue_fractionalTraceOperator,traceLp_classical]
  rw [he]
  exact globalTestFunctionBoundaryLpLinear_apply_ae
    (Ω := (Ds.carrier : Set (Space (m+1)))) (ENNReal.ofReal p) ⟨φ,subset_univ _⟩

theorem original_compact_boundary_datum_eq_of_frontier
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (φ ψ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hEq : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (m+1))))) :
    originalSmoothBoundaryDatum (toSourceDomain D) hp φ.toFun φ.contDiff=
      originalSmoothBoundaryDatum (toSourceDomain D) hp ψ.toFun ψ.contDiff := by
  apply boundaryValue_injective (toSourceDomain D)
  apply Lp.ext
  have hΓ : ∀ᵐ x ∂boundarySurfaceMeasure D,x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [original_compact_boundary_value_ae D hp φ,
    original_compact_boundary_value_ae D hp ψ,hΓ] with x hx hy hΓx
  exact hx.trans ((hEq hΓx).trans hy.symm)

theorem sameTrace_compact_replacement
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1))
    (hMemH : MemW1p D.carrier p H hH)
    (φ ψ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hEq : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (m+1)))))
    (hSame : SameTrace D.carrier p H φ.toFun hH (gradient φ.toFun)) :
    SameTrace D.carrier p H ψ.toFun hH (gradient ψ.toFun) := by
  let Ds := toSourceDomain D
  let hHS := (memW1p_iff_source D.carrier p H hH).mp hMemH
  have hTraceH := original_sameTrace_geometricTrace_smoothDatum
    Ds hp φ.toFun φ.contDiff H hH hHS hSame
  have hDatum := original_compact_boundary_datum_eq_of_frontier D hp φ ψ hEq
  have hEqTrace := hTraceH.trans (congrArg (boundaryValue Ds) hDatum)
  exact (geometricTrace_eq_iff_sameTrace Ds hHS
    (originalSmoothDatumMemW1p (p := p) Ds ψ.toFun ψ.contDiff)).mp
      (hEqTrace.trans (geometricTrace_originalSmoothBoundaryDatum Ds hp ψ.toFun ψ.contDiff).symm)

end PalomarPaper
end
