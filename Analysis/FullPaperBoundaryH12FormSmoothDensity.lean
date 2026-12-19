module
public import FullPaperBoundaryH12NativeFormPullback
public import CompactBoundaryTraceDensity
public import DensePhysicalTestPolarization
/-! True compact smooth trace density identifies ANY given bounded full rough
H^(1/2) form with a native form from its actual smooth diagonal costs.
No topology or norm is imposed on the LF indexing family, and no smooth
completion replaces the full boundary carrier. Codex AI; actual trace-density
and arbitrary-index real polarization are attributed to the existing proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem coeFn_realLpExponentCast {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {P Q : ENNReal} [Fact (1≤P)] [Fact (1≤Q)]
    (hPQ : P=Q) (f : Lp ℝ P μ) :
    (realLpExponentCast μ hPQ f : E→ℝ)=(f : E→ℝ) := by
  subst Q
  rfl

theorem compact_boundary_trace_value_zeroExtension {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    (boundaryValue (toSourceDomain D)
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ)) : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D (fun x => φ (x : Space (m+1))) := by
  have hF := compactBoundaryFractionalTrace_value_ae (toSourceDomain D) φ
  dsimp only [physicalBoundaryValueTwo,ContinuousLinearMap.comp_apply] at hF
  rw [coeFn_realLpExponentCast] at hF
  have hΓ : ∀ᵐ x∂boundarySurfaceMeasure D,
      x∈frontier (D.carrier : Set (Space (m+1))) := by
    simpa only [boundarySurfaceMeasure,Nat.add_sub_cancel] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        isClosed_frontier.measurableSet)
  filter_upwards [hF,hΓ] with x hx hxΓ
  simpa only [boundaryZeroExtension,dif_pos hxΓ] using! hx

theorem compact_boundary_trace_mem_and_datum {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    MemBoundaryH12 D (fun x => φ (x : Space (m+1))) ∧
      boundaryH12NativeDatum D (fun x => φ (x : Space (m+1)))=
        physicalFractionalTraceTwo (toSourceDomain D)
          (compactBoundaryLift (toSourceDomain D) φ) := by
  have hVal := compact_boundary_trace_value_zeroExtension D φ
  have hMem := (memBoundaryH12_iff_exists_native_boundaryDatum D _).mpr ⟨_,hVal⟩
  exact ⟨hMem,boundaryH12NativeDatum_eq D _ hMem _ hVal⟩

theorem nativeBoundaryH12FormPullback_compact_traces {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (φ ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    nativeBoundaryH12FormPullback D A B hB
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) ψ))=
      B (fun x => φ (x : Space (m+1))) (fun x => ψ (x : Space (m+1))) := by
  have hφ := compact_boundary_trace_mem_and_datum D φ
  have hψ := compact_boundary_trace_mem_and_datum D ψ
  have hEq := boundaryH12FormOfNative_pullback D A B hB _ _ hφ.1 hψ.1
  simpa only [boundaryH12FormOfNative,hφ.2,hψ.2] using hEq

theorem nativeBoundaryH12FormPullback_eq_of_compact_diagonal {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (Q : BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (BoundaryData (toSourceDomain D) (2 : ℝ)))
    (hSym : ∀ F G,Q F G=Q G F)
    (hDiag : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ),
      B (fun x => φ (x : Space (m+1))) (fun x => φ (x : Space (m+1)))=
        Q (physicalFractionalTraceTwo (toSourceDomain D)
          (compactBoundaryLift (toSourceDomain D) φ))
          (physicalFractionalTraceTwo (toSourceDomain D)
            (compactBoundaryLift (toSourceDomain D) φ))) :
    nativeBoundaryH12FormPullback D A B hB=Q := by
  apply HilbertBoundary.eq_of_symmetric_diagonal_eq_on_arbitrary_denseRange
    _ Q (nativeBoundaryH12FormPullback_symmetric D A B hB) hSym
    (fun φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ) =>
      physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))
    (denseRange_compactBoundaryFractionalTrace (toSourceDomain D))
  intro φ
  rw [nativeBoundaryH12FormPullback_compact_traces]
  exact hDiag φ

end PalomarPaper
end
