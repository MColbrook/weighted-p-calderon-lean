module
public import FullPaperBoundaryH12FormSmoothDensity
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

theorem boundaryH12Form_eq_native_of_compact_diagonal {m : ℕ}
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
            (compactBoundaryLift (toSourceDomain D) φ)))
    (f g : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f) (hg : MemBoundaryH12 D g) :
    B f g=boundaryH12FormOfNative D Q f g := by
  have hEq := nativeBoundaryH12FormPullback_eq_of_compact_diagonal D A B hB Q hSym hDiag
  have hRecover := boundaryH12FormOfNative_pullback D A B hB f g hf hg
  rw [hEq] at hRecover
  exact hRecover.symm

end PalomarPaper
end
