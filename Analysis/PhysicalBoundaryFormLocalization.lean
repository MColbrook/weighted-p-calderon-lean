module
public import PhysicalSmoothKernelForm

/-! The SAME real physical cutoff in both slots of an actual bounded
boundary form, as a genuine bounded map to the strong dual. True dense
trace testing identifies it with the constructed smooth kernel form on
ALL physical data. For a genuinely symmetric input form the SAME compact
smooth kernel supplies an actual ambient infinity output representative
for every rough H1/2 input. No symmetry of an arbitrary chosen ambient
kernel, classical value of rough data or smoothing certificate is used.
New Codex AI assembly with actual bounded trace,
Lp kernel and real Hilbert foundations attributed in imported proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 def physicalBoundaryLocalizeForm (D : SmoothBoundedDomain (m+1))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2)) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  let M := physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
  ((ContinuousLinearMap.compL ℝ (BoundaryData D 2) (BoundaryData D 2) ℝ).flip M).comp (Q.comp M)

 theorem physicalBoundaryLocalizeForm_apply (D : SmoothBoundedDomain (m+1))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2)) (F G : BoundaryData D 2) :
    physicalBoundaryLocalizeForm D η Q F G=
      Q (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
        (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport G) := rfl

 theorem physicalBoundaryLocalizeForm_symmetric (D : SmoothBoundedDomain (m+1))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSym : ∀ F G,Q F G=Q G F) (F G : BoundaryData D 2) :
    physicalBoundaryLocalizeForm D η Q F G=physicalBoundaryLocalizeForm D η Q G F := hSym _ _

 theorem physicalBoundaryLocalizeForm_eq_kernel_of_test_identity
    (D : SmoothBoundedDomain (m+1)) (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hQ : ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      Q (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D a)))
        (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D b)))=
        ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν) :
    physicalBoundaryLocalizeForm D η Q=physicalSmoothKernelBoundaryForm D K hK hKc :=
  physicalBoundaryForm_eq_smoothKernel_of_test_identity D (physicalBoundaryLocalizeForm D η Q) K hK hKc hQ

 theorem physicalBoundaryLocalizeForm_exists_smooth_reading_of_test_identity
    (D : SmoothBoundedDomain (m+1)) (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSym : ∀ F G,Q F G=Q G F)
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hQ : ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      Q (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D a)))
        (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D b)))=
        ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν) :
    ∀ F : BoundaryData D 2,∃ u : Space (m+1) → ℝ,ContDiff ℝ ∞ u ∧
      ∀ G : BoundaryData D 2,
        let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
        Integrable (fun x => u x*physicalBoundaryValueTwo D G x) ν ∧
          Q (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
            (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport G)=
            ∫ x,u x*physicalBoundaryValueTwo D G x ∂ν :=
  physicalBoundaryForm_exists_smooth_reading_of_test_identity D (physicalBoundaryLocalizeForm D η Q)
    (physicalBoundaryLocalizeForm_symmetric D η Q hSym) K hK hKc hQ

end WeightedCalderon.GreenSource
