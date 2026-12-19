module
public import FullPaperBoundaryHNSobolevEquivalence
public import FullPaperBoundarySobolevMapPrimitives
public import ActualCompactKernelNegativeBoundarySobolevBound
public import FullPaperBoundaryKernelSourceBridge
/-! The SAME full rough localized DN difference has actual quantitative
dual and H^{-M}->H^M extensions in the literal Mathlib-only carriers.
The dual minus-half bound is its full H12 test norm. Every integer and
every rough negative input is included. No kernel symmetry or output
regularity/norm certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.BoundarySobolev
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1≤ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

theorem boundaryL2ToHMinusN_eq_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ)
    (F : Lp ℝ 2 (boundarySurfaceMeasure D)) :
    boundaryL2ToHMinusN D A N F=l2ToSobolevDual (boundaryHNBase D A N) F := rfl

theorem boundaryH12L2Value_eq_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) (hf : MemBoundaryH12 D f) :
    boundaryH12L2Value D f hf=
      physicalBoundaryValueTwo (toSourceDomain D) (boundaryH12NativeDatum D f) := by
  apply Lp.ext
  exact hf.1.coeFn_toLp.trans (physical_boundaryH12_datum_value_ae D f hf).symm

theorem localized_boundary_Sobolev_extensions_of_smooth_kernel {m : ℕ} [NeZero m]
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D A B)
    (hBbar : IsBoundedSymmetricBoundaryH12Form D A Bbar)
    (eta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (K : Space (m+1)×Space (m+1)→ℝ)
    (hKernel : HasSmoothBoundaryKernelDifference D B Bbar eta.toFun K) :
    HasLocalizedBoundarySobolevExtensions D A B Bbar eta := by
  letI := smoothBoundaryAtlasToNative D A
  let Ds := toSourceDomain D
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  letI : IsFiniteMeasure ν :=
    ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas
      (Ω:=(D.carrier : Set (Space (m+1))))⟩
  let V : BoundaryData Ds (2:ℝ) →L[ℝ] Lp ℝ 2 ν := physicalBoundaryValueTwo Ds
  have hReading (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
      (hf : MemBoundaryH12 D f) (x : Space (m+1)) :
      smoothCompactKernelReading ν K hKernel.1 hKernel.2.1
        (V (boundaryH12NativeDatum D f)) x=boundaryKernelReading D K f x := by
    rw [(smoothCompactKernelReading_integral ν K hKernel.1 hKernel.2.1 _ x).2]
    apply integral_congr_ae
    filter_upwards [physical_boundaryH12_datum_value_ae D f hf] with y hy
    have hy' : V (boundaryH12NativeDatum D f) y=boundaryZeroExtension D f y := hy
    rw [hy']
  constructor
  · intro N
    obtain ⟨L,hL,hNorm⟩ := exists_compactKernel_boundaryInteger_operator_on_rough_input
      m N (D.carrier : Set (Space (m+1))) A.inverse_smooth K hKernel.1 hKernel.2.1 V
    obtain ⟨e,he⟩ := exists_boundaryHN_source_equivalence D A N
    let R : BoundaryData Ds (2:ℝ) →L[ℝ] BoundaryHN D A N := e.toContinuousLinearMap.comp L
    let S : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→BoundaryHN D A N :=
      fun f => R (boundaryH12NativeDatum D f)
    obtain ⟨C,hC,hBound⟩ := exists_native_boundary_map_atlas_norm_bound D A R
    have hBase (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
        (hf : MemBoundaryH12 D f) :
        (boundaryHNBase D A N (S f) : Space (m+1)→ℝ)=ᵐ[ν] boundaryKernelReading D K f := by
      change (boundaryHNBase D A N (e (L (boundaryH12NativeDatum D f))) :
        Space (m+1)→ℝ)=ᵐ[ν] _
      rw [he]
      exact (hL (boundaryH12NativeDatum D f)).trans (.of_forall (hReading f hf))
    refine ⟨S,C,hC,native_boundary_map_is_H12_linear D R,hBound,?_,?_⟩
    · intro F g hg
      calc
        |F (S g)|=‖F (S g)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F‖*‖S g‖ := F.le_opNorm _
        _ ≤ ‖F‖*(C*boundaryH12AtlasNorm D A g) :=
          mul_le_mul_of_nonneg_left (hBound g hg) (norm_nonneg F)
        _ = C*‖F‖*boundaryH12AtlasNorm D A g := by ring
    · intro f g hf hg
      rw [boundaryL2ToHMinusN_eq_source,l2ToSobolevDual_apply,MeasureTheory.L2.inner_def]
      have hProduct :
          (fun x => inner ℝ (boundaryH12L2Value D f hf x) (boundaryHNBase D A N (S g) x))
            =ᵐ[ν] fun x => boundaryZeroExtension D f x*boundaryKernelReading D K g x := by
        filter_upwards [hf.1.coeFn_toLp,hBase g hg] with x hx hG
        change inner ℝ (boundaryH12L2Value D f hf x) (boundaryHNBase D A N (S g) x)=_
        have hx' : boundaryH12L2Value D f hf x=boundaryZeroExtension D f x := hx
        rw [hx',hG]
        simp only [RCLike.inner_apply,conj_trivial]
        ring
      exact (integral_congr_ae hProduct).trans (hKernel.2.2.2.2.1 f g hf hg).2.symm
  · intro M
    obtain ⟨T,hTBound,hTSmooth,hT⟩ := exists_compactKernel_negative_boundaryInteger_operator
      m M M (D.carrier : Set (Space (m+1))) A.inverse_smooth K hKernel.1 hKernel.2.1
    obtain ⟨e,he⟩ := exists_boundaryHN_source_equivalence D A M
    let R : BoundaryHMinusN D A M →L[ℝ] BoundaryHN D A M :=
      transportedStrongDualEndomorphism e T
    have hRBase (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
        (hf : MemBoundaryH12 D f) :
        (boundaryHNBase D A M (R (boundaryL2ToHMinusN D A M (boundaryH12L2Value D f hf))) :
          Space (m+1)→ℝ)=ᵐ[ν] boundaryKernelReading D K f := by
      have hp :
          R (boundaryL2ToHMinusN D A M (boundaryH12L2Value D f hf))=
            e (T (l2ToSobolevDual
              (boundaryIntegerBase m M (D.carrier : Set (Space (m+1))))
              (V (boundaryH12NativeDatum D f)))) := by
        rw [boundaryL2ToHMinusN_eq_source]
        change transportedStrongDualEndomorphism e T
          (l2ToSobolevDual (boundaryHNBase D A M) (boundaryH12L2Value D f hf))=_
        exact (transportedStrongDualEndomorphism_on_L2
          (boundaryIntegerBase m M (D.carrier : Set (Space (m+1))))
          (boundaryHNBase D A M) e he T (boundaryH12L2Value D f hf)).trans
            (congrArg (fun v => e (T (l2ToSobolevDual
              (boundaryIntegerBase m M (D.carrier : Set (Space (m+1)))) v)))
              (boundaryH12L2Value_eq_native D f hf))
      rw [hp,he]
      exact (hT (V (boundaryH12NativeDatum D f))).trans (.of_forall (hReading f hf))
    obtain ⟨C,hC,hRBound⟩ := transportedStrongDualEndomorphism_bound e T
    refine ⟨R,C,hC,hRBound,?_⟩
    · intro f g hf hg
      have hRaw := hKernel.2.2.2.2.1 g f hg hf
      have hEtaF := hKernel.2.2.1 f hf
      have hEtaG := hKernel.2.2.1 g hg
      have hSym :
          B (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)-
            Bbar (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)=
          B (cutoffBoundaryValue D eta.toFun g) (cutoffBoundaryValue D eta.toFun f)-
            Bbar (cutoffBoundaryValue D eta.toFun g) (cutoffBoundaryValue D eta.toFun f) := by
        rw [hB.1 _ _ hEtaF hEtaG,hBbar.1 _ _ hEtaF hEtaG]
      have hProduct :
          (fun x => boundaryZeroExtension D g x*boundaryKernelReading D K f x)=ᵐ[ν]
          fun x => boundaryHNBase D A M
            (R (boundaryL2ToHMinusN D A M (boundaryH12L2Value D f hf))) x*
              boundaryZeroExtension D g x := by
        filter_upwards [hRBase f hf] with x hx
        rw [hx]
        exact mul_comm _ _
      exact ⟨hRaw.1.congr hProduct,hSym.trans (hRaw.2.trans (integral_congr_ae hProduct))⟩

end PalomarPaper
end
