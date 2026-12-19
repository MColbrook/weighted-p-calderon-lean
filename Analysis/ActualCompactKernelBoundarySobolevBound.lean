module
public import ActualBoundaryIntegerSobolev
public import SmoothCompactKernelL2Operator
/-! Quantitative ALL-order boundary smoothing from one actual compact smooth
kernel. The operator is constructed on EVERY rough surface L2 class.
For each integer order ONE constant is chosen BEFORE ALL inputs, using
the full weak-jet boundary graph and the genuine closed graph theorem.
Codex AI; attributed PDEAtlas and Mathlib reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open Set MeasureTheory SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compactKernel_boundaryInteger_operator
    (m k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    letI : IsFiniteMeasure (surfaceMeasure Ω) :=
      ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
    ∃ L : Lp ℝ 2 (surfaceMeasure Ω) →L[ℝ] boundaryIntegerGraph m k Ω,
      (∀ F,(boundaryIntegerBase m k Ω (L F) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[surfaceMeasure Ω]
          smoothCompactKernelReading (surfaceMeasure Ω) K hK hKc F) ∧
      ∃ C : ℝ,0<C ∧ ∀ F,‖L F‖≤C*‖F‖ := by
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
  obtain ⟨T,hT⟩ := exists_smoothCompactKernelL2Operator (surfaceMeasure Ω) K hK hKc
  obtain ⟨L,hL,C,hC,hBound⟩ :=
    exists_bounded_boundaryInteger_lift_of_smooth_readings m k Ω hInv T
      (fun F => ⟨smoothCompactKernelReading (surfaceMeasure Ω) K hK hKc F,
        smoothCompactKernelReading_contDiff (surfaceMeasure Ω) K hK hKc F,hT F⟩)
  refine ⟨L,?_,C,hC,hBound⟩
  intro F
  have hEq : boundaryIntegerBase m k Ω (L F)=T F :=
    congrArg (fun Q : Lp ℝ 2 (surfaceMeasure Ω) →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω) =>
      Q F) hL
  rw [hEq]
  exact hT F

theorem exists_compactKernel_boundaryInteger_operator_on_rough_input
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (hInv : ∀ i,ContDiff ℝ ∞ (A.chart i).symm)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (V : E →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω)) :
    letI : IsFiniteMeasure (surfaceMeasure Ω) :=
      ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
    ∃ L : E →L[ℝ] boundaryIntegerGraph m k Ω,
      (∀ e,(boundaryIntegerBase m k Ω (L e) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[surfaceMeasure Ω]
          smoothCompactKernelReading (surfaceMeasure Ω) K hK hKc (V e)) ∧
      ∃ C : ℝ,0<C ∧ ∀ e,‖L e‖≤C*‖e‖ := by
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω:=Ω)⟩
  obtain ⟨L,hL,C,hC,hBound⟩ :=
    exists_compactKernel_boundaryInteger_operator m k Ω hInv K hK hKc
  refine ⟨L.comp V,fun e => hL (V e),‖L.comp V‖+1,by positivity,fun e => ?_⟩
  exact ((L.comp V).le_opNorm e).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (norm_nonneg e))

end WeightedCalderon.BoundarySobolev
end
