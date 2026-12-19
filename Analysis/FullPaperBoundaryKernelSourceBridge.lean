module
public import production_contract_full.BoundaryKernelVocabulary
public import FullPaperSmoothBoundaryH12Bridge
public import PhysicalBoundaryFormLocalization
/-! Transport the SAME actual compact smooth boundary kernel to the literal
full rough carrier and Hausdorff-surface integrals. Real cutoffs preserve the
actual H^(1/2) datum; exponent casts are proved by equality elimination.
Codex AI; attributed actual physical cutoff, L2 kernel and trace proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalBoundaryValueTwo_coe_eq_boundaryValue {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (F : BoundaryData (toSourceDomain D) (2 : ℝ)) :
    (physicalBoundaryValueTwo (toSourceDomain D) F : Space (m+1)→ℝ)=
      (WeakProblem.boundaryValue (toSourceDomain D) F : Space (m+1)→ℝ) := by
  simpa only [physicalBoundaryValueTwo,ContinuousLinearMap.comp_apply] using!
    (native_realLpExponentCast_coe_eq
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
        ((toSourceDomain D).carrier : Set (Space (m+1))))
      (by norm_num : ENNReal.ofReal (2 : ℝ)=(2 : ENNReal))
      (WeakProblem.boundaryValue (toSourceDomain D) F))

theorem physical_boundaryH12_datum_value_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f) :
    (physicalBoundaryValueTwo (toSourceDomain D) (boundaryH12NativeDatum D f) :
      Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
  rw [physicalBoundaryValueTwo_coe_eq_boundaryValue]
  exact boundaryH12NativeDatum_value D f hf

theorem memBoundaryH12_cutoff_and_datum {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (theta : SmoothTest (⊤ : Opens (Space (m+1))))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f) :
    MemBoundaryH12 D (cutoffBoundaryValue D theta.toFun f) ∧
    boundaryH12NativeDatum D (cutoffBoundaryValue D theta.toFun f)=
      physicalBoundaryCutoff (toSourceDomain D) theta.toFun theta.contDiff
        theta.hasCompactSupport (boundaryH12NativeDatum D f) := by
  let Ds := toSourceDomain D
  let F := boundaryH12NativeDatum D f
  let CF := physicalBoundaryCutoff Ds theta.toFun theta.contDiff theta.hasCompactSupport F
  have hVal : (WeakProblem.boundaryValue Ds CF : Space (m+1)→ℝ)
      =ᵐ[boundarySurfaceMeasure D]
        boundaryZeroExtension D (cutoffBoundaryValue D theta.toFun f) := by
    rw [←physicalBoundaryValueTwo_coe_eq_boundaryValue D CF]
    have h0 := physicalBoundaryCutoff_value Ds theta.toFun theta.contDiff
      theta.hasCompactSupport F
    have hMul := compactSurfaceMultiplier_apply_ae Ds theta.toFun theta.contDiff.continuous
      theta.hasCompactSupport (physicalBoundaryValueTwo Ds F)
    have hRead := physical_boundaryH12_datum_value_ae D f hf
    have hFrontier : ∀ᵐ x ∂boundarySurfaceMeasure D,
        x∈frontier (D.carrier : Set (Space (m+1))) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    change (physicalBoundaryValueTwo Ds CF : Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D] _
    dsimp only [CF]
    rw [h0]
    filter_upwards [hMul,hRead,hFrontier] with x hmx hfx hx
    rw [hmx,hfx]
    simp only [boundaryZeroExtension,dif_pos hx,cutoffBoundaryValue]
  have hMem := (memBoundaryH12_iff_exists_native_boundaryDatum D _).mpr ⟨CF,hVal⟩
  exact ⟨hMem,boundaryH12NativeDatum_eq D _ hMem CF hVal⟩

theorem smooth_boundary_kernel_difference_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (theta : SmoothTest (⊤ : Opens (Space (m+1))))
    (Q Qbar : BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (BoundaryData (toSourceDomain D) (2 : ℝ)))
    (hSym : ∀ F G,Q F G=Q G F) (hSymbar : ∀ F G,Qbar F G=Qbar G F)
    (K : Space (m+1)×Space (m+1)→ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hDiff : physicalBoundaryLocalizeForm (toSourceDomain D) theta (Q-Qbar)=
      physicalSmoothKernelBoundaryForm (toSourceDomain D) K hK hKc) :
    HasSmoothBoundaryKernelDifference D (boundaryH12FormOfNative D Q)
      (boundaryH12FormOfNative D Qbar) theta.toFun K := by
  let Ds := toSourceDomain D
  let ν := boundarySurfaceMeasure D
  letI := Ds.geometricAtlas
  letI : IsFiniteMeasure ν :=
    ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas
      (Ω := (Ds.carrier : Set (Space (m+1))))⟩
  have hLocal (f g : frontier (D.carrier : Set (Space (m+1)))→ℝ)
      (hf : MemBoundaryH12 D f) (hg : MemBoundaryH12 D g) :
      boundaryH12FormOfNative D Q (cutoffBoundaryValue D theta.toFun f)
          (cutoffBoundaryValue D theta.toFun g)-
        boundaryH12FormOfNative D Qbar (cutoffBoundaryValue D theta.toFun f)
          (cutoffBoundaryValue D theta.toFun g)=
        physicalSmoothKernelBoundaryForm Ds K hK hKc
          (boundaryH12NativeDatum D f) (boundaryH12NativeDatum D g) := by
    unfold boundaryH12FormOfNative
    rw [(memBoundaryH12_cutoff_and_datum D theta f hf).2,
      (memBoundaryH12_cutoff_and_datum D theta g hg).2]
    change physicalBoundaryLocalizeForm Ds theta (Q-Qbar)
      (boundaryH12NativeDatum D f) (boundaryH12NativeDatum D g)=_
    rw [hDiff]
  have hReading (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
      (hf : MemBoundaryH12 D f) (x : Space (m+1)) :
      smoothCompactKernelReading ν K hK hKc
        (physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D f)) x=
        boundaryKernelReading D K f x := by
    refine (smoothCompactKernelReading_integral ν K hK hKc _ x).2.trans ?_
    apply integral_congr_ae
    filter_upwards [physical_boundaryH12_datum_value_ae D f hf] with y hy
    rw [hy]
  have hSymdiff : ∀ F G,(Q-Qbar) F G=(Q-Qbar) G F := by
    intro F G
    simp only [ContinuousLinearMap.sub_apply,hSym F G,hSymbar F G]
  have hKernelSym (F G : BoundaryData Ds (2 : ℝ)) :
      physicalSmoothKernelBoundaryForm Ds K hK hKc F G=
        physicalSmoothKernelBoundaryForm Ds K hK hKc G F := by
    rw [←hDiff]
    exact physicalBoundaryLocalizeForm_symmetric Ds theta (Q-Qbar) hSymdiff F G
  refine ⟨hK,hKc,?_,?_,?_,?_⟩
  · intro f hf
    exact (memBoundaryH12_cutoff_and_datum D theta f hf).1
  · intro f hf x
    have hi := (smoothCompactKernelReading_integral ν K hK hKc
      (physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D f)) x).1
    apply hi.congr
    filter_upwards [physical_boundaryH12_datum_value_ae D f hf] with y hy
    rw [hy]
  · intro f g hf hg
    have hi := physicalSmoothKernelBoundaryForm_integral Ds K hK hKc
      (boundaryH12NativeDatum D f) (boundaryH12NativeDatum D g)
    have he : (fun x => physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D f) x*
        smoothCompactKernelReading ν K hK hKc
          (physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D g)) x)=ᵐ[ν]
        fun x => boundaryZeroExtension D f x*boundaryKernelReading D K g x := by
      filter_upwards [physical_boundaryH12_datum_value_ae D f hf] with x hx
      rw [hx,hReading g hg]
    exact ⟨hi.1.congr he,(hLocal f g hf hg).trans
      (hi.2.trans (integral_congr_ae he))⟩
  · intro f hf
    let u := smoothCompactKernelReading ν K hK hKc
      (physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D f))
    refine ⟨u,smoothCompactKernelReading_contDiff ν K hK hKc _,?_⟩
    intro g hg
    have hi := physicalSmoothKernelBoundaryForm_integral Ds K hK hKc
      (boundaryH12NativeDatum D g) (boundaryH12NativeDatum D f)
    have he : (fun x => physicalBoundaryValueTwo Ds (boundaryH12NativeDatum D g) x*u x)
        =ᵐ[ν] fun x => u x*boundaryZeroExtension D g x := by
      filter_upwards [physical_boundaryH12_datum_value_ae D g hg] with x hx
      rw [hx,mul_comm]
    exact ⟨hi.1.congr he,(hLocal f g hf hg).trans
      ((hKernelSym _ _).trans (hi.2.trans (integral_congr_ae he)))⟩

end PalomarPaper
end
