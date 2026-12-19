module
public import BoundaryOneSidedKernelAESupport
public import ActualCompactKernelBoundarySobolevBound
public import FullPaperBoundaryH12NormBridge
/-! The literal one-sided H^(1/2) to EVERY H^k estimate for the SAME
localized form response. The full fixed input region is retained.
No input cutoff eta is inserted into the response equation.
The kernel is an intermediate already-constructed kernel; original
Corollary 2.2 data will construct it via the fixed-region plateau.
Codex AI; full physical H12 and actual atlas
weak-jet/closed-graph results are reused with their attribution. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.BoundarySobolev
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1≤ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

theorem exists_one_sided_boundary_kernel_Hk_estimate {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (hBbar : IsBoundedSymmetricBoundaryH12Form D A Bbar)
    (chi eta : SmoothTest (⊤ : Opens (Space (m+1))))
    (K : Space (m+1)×Space (m+1)→ℝ)
    (hKernel : HasSmoothBoundaryKernelDifference D B Bbar chi.toFun K)
    (S : Set (Space (m+1)))
    (hChiS : EqOn chi.toFun (fun _ => 1) S)
    (hChiEta : EqOn chi.toFun (fun _ => 1)
      (tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))))
    (k : ℕ) :
    letI := smoothBoundaryAtlasToNative D A
    ∃ L : BoundaryData (toSourceDomain D) (2:ℝ) →L[ℝ]
        boundaryIntegerGraph m k (D.carrier : Set (Space (m+1))),
      (∃ C : ℝ,0<C ∧ ∀ F,‖L F‖≤C*‖F‖) ∧
      (∃ C : ℝ,0<C ∧ ∀ f,MemBoundaryH12 D f →
        ‖L (boundaryH12NativeDatum D f)‖≤C*boundaryH12AtlasNorm D A f) ∧
      ∀ f,MemBoundaryH12 D f →
        (∀ᵐ x ∂boundarySurfaceMeasure D,x∉S → boundaryZeroExtension D f x=0) →
        ∀ g,MemBoundaryH12 D g →
          Integrable (fun x =>
            (boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
              (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ) x*
                boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
          B f (cutoffBoundaryValue D eta.toFun g)-
            Bbar f (cutoffBoundaryValue D eta.toFun g)=
            ∫ x,(boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
              (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ) x*
                boundaryZeroExtension D g x ∂boundarySurfaceMeasure D := by
  letI := smoothBoundaryAtlasToNative D A
  let Ds := toSourceDomain D
  let ν := boundarySurfaceMeasure D
  letI : IsFiniteMeasure ν :=
    ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas
      (Ω:=(D.carrier : Set (Space (m+1))))⟩
  let Kout : Space (m+1)×Space (m+1)→ℝ := fun z => eta.toFun z.1*K z
  have hKout : ContDiff ℝ ∞ Kout := (eta.contDiff.comp contDiff_fst).mul hKernel.1
  have hKoutC : HasCompactSupport Kout := hKernel.2.1.mul_left
  let V : BoundaryData Ds (2:ℝ) →L[ℝ] Lp ℝ 2 ν := physicalBoundaryValueTwo Ds
  obtain ⟨L,hRead,C,hC,hBound⟩ :=
    exists_compactKernel_boundaryInteger_operator_on_rough_input
      m k (D.carrier : Set (Space (m+1))) A.inverse_smooth Kout hKout hKoutC V
  have hReading (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
      (hf : MemBoundaryH12 D f) (x : Space (m+1)) :
      smoothCompactKernelReading ν Kout hKout hKoutC
        (V (boundaryH12NativeDatum D f)) x=
      eta.toFun x*boundaryKernelReading D K f x := by
    rw [(smoothCompactKernelReading_integral ν Kout hKout hKoutC _ x).2,
      boundaryKernelReading,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [physical_boundaryH12_datum_value_ae D f hf] with y hy
    change (eta.toFun x*K (x,y))*
      physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D f) y=
        eta.toFun x*(K (x,y)*boundaryZeroExtension D f y)
    rw [hy]
    ring
  obtain ⟨CN,hCN,hNorm⟩ := exists_native_boundaryH12_norm_bound D A
  have hAtlasNonneg (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) :
      0≤boundaryH12AtlasNorm D A f := by
    unfold boundaryH12AtlasNorm localH12Norm
    positivity
  refine ⟨L,⟨C,hC,hBound⟩,⟨C*(CN+1),mul_pos hC (by linarith),?_⟩,?_⟩
  · intro f hf
    have hn := hNorm (boundaryH12NativeDatum D f) f (boundaryH12NativeDatum_value D f hf)
    calc
      ‖L (boundaryH12NativeDatum D f)‖≤C*‖boundaryH12NativeDatum D f‖ := hBound _
      _ ≤ C*(CN*boundaryH12AtlasNorm D A f) :=
        mul_le_mul_of_nonneg_left hn hC.le
      _ ≤ C*(CN+1)*boundaryH12AtlasNorm D A f := by
        nlinarith [hAtlasNonneg f]
  · intro f hf hSupport g hg
    have hResponse := one_sided_boundary_kernel_response_of_ae_support
      D A B Bbar hB hBbar chi eta K hKernel S hChiS hChiEta f hf hSupport g hg
    have hAE :
        (boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
          (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ)
          =ᵐ[ν] fun x => eta.toFun x*boundaryKernelReading D K f x :=
      (hRead (boundaryH12NativeDatum D f)).trans
        (.of_forall (hReading f hf))
    have hProduct :
        (fun x => (eta x*boundaryKernelReading D K f x)*boundaryZeroExtension D g x)
          =ᵐ[ν] fun x =>
          (boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
            (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ) x*
              boundaryZeroExtension D g x := by
      filter_upwards [hAE] with x hx
      rw [hx]
      rfl
    exact ⟨hResponse.1.congr hProduct,hResponse.2.trans (integral_congr_ae hProduct)⟩

end PalomarPaper
end
