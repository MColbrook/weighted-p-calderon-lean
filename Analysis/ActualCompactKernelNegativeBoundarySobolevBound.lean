module
public import ActualBoundaryIntegerKernelRows
public import ActualCompactKernelBoundarySobolevBound
public import BoundarySobolevDualExtension
public import ActualSmoothCompactDualRowL2Operator
/-! Quantitative smoothing of the SAME compact kernel on ALL negative
boundary Sobolev inputs. The domain is the FULL strong dual of the
actual H^M weak-jet graph, and the target is the FULL H^N graph.
Rows, the dual-to-L2 operator, smooth readings and the bounded H^N lift
are ALL constructed. Agreement on every rough L2 input is proved from
the literal SAME kernel row, so this is an extension of that operator.
Codex AI; Root's genuine compact-dual-row
operator and attributed PDEAtlas/Mathlib graph calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set MeasureTheory SobolevSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compactKernel_negative_boundaryInteger_operator
    (m M N : ℕ) [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    letI : IsFiniteMeasure (surfaceMeasure Ω) :=
      ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
    ∃ L : StrongDual ℝ (boundaryIntegerGraph m M Ω) →L[ℝ]
        boundaryIntegerGraph m N Ω,
      (∃ C : ℝ,0<C ∧ ∀ F,‖L F‖≤C*‖F‖) ∧
      (∀ F,∃ u : EuclideanSpace ℝ (Fin (m+1))→ℝ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        (boundaryIntegerBase m N Ω (L F) :
          EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[surfaceMeasure Ω] u) ∧
      ∀ F : Lp ℝ 2 (surfaceMeasure Ω),
        (boundaryIntegerBase m N Ω
          (L (l2ToSobolevDual (boundaryIntegerBase m M Ω) F)) :
          EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[surfaceMeasure Ω]
            smoothCompactKernelReading (surfaceMeasure Ω) K hK hKc F := by
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
  obtain ⟨R,hR,hRc,hRb,MR,hMR,hRBound⟩ :=
    exists_smooth_boundaryInteger_kernel_rows m M Ω hInv K hK hKc
  obtain ⟨T,CT,hCT,hT,hTBound,hTSmooth,hTCompact⟩ :=
    exists_actual_smooth_compact_dual_row_L2_operator
      (surfaceMeasure Ω) id measurable_id R hR hRc MR hRBound
  obtain ⟨L,hL,CL,hCL,hLBound⟩ :=
    exists_bounded_boundaryInteger_lift_of_smooth_readings m N Ω hInv T
      (fun F => ⟨fun x => F (R x),hTSmooth F,hT F⟩)
  have hReading (F : StrongDual ℝ (boundaryIntegerGraph m M Ω)) :
      (boundaryIntegerBase m N Ω (L F) :
        EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[surfaceMeasure Ω] fun x => F (R x) := by
    have he : boundaryIntegerBase m N Ω (L F)=T F :=
      congrArg (fun Q : StrongDual ℝ (boundaryIntegerGraph m M Ω) →L[ℝ]
        Lp ℝ 2 (surfaceMeasure Ω) => Q F) hL
    rw [he]
    exact hT F
  refine ⟨L,⟨CL,hCL,hLBound⟩,fun F =>
    ⟨fun x => F (R x),hTSmooth F,hTCompact F,hReading F⟩,?_⟩
  intro F
  have hp (x : EuclideanSpace ℝ (Fin (m+1))) :
      l2ToSobolevDual (boundaryIntegerBase m M Ω) F (R x)=
        smoothCompactKernelReading (surfaceMeasure Ω) K hK hKc F x := by
    rw [l2ToSobolevDual_apply,hRb x]
    exact real_inner_comm _ _
  exact (hReading (l2ToSobolevDual (boundaryIntegerBase m M Ω) F)).trans
    (.of_forall hp)

end WeightedCalderon.BoundarySobolev
end
