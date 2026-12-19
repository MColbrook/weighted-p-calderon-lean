module
public import BoundaryOneSidedKernelAlgebra
/-! One-sided response for the FULL rough AE-supported input class.
No representative is required to vanish pointwise outside the fixed
support region. True AE invariance of the given forms removes the
auxiliary input cutoff. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem one_sided_boundary_kernel_response_of_ae_support {m : ℕ}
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
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hf : MemBoundaryH12 D f)
    (hSupport : ∀ᵐ x ∂boundarySurfaceMeasure D,
      x∉S → boundaryZeroExtension D f x=0) :
    ∀ g,MemBoundaryH12 D g →
      Integrable (fun x => (eta x*boundaryKernelReading D K f x)*
        boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
      B f (cutoffBoundaryValue D eta.toFun g)-
        Bbar f (cutoffBoundaryValue D eta.toFun g)=
          ∫ x,(eta x*boundaryKernelReading D K f x)*
            boundaryZeroExtension D g x ∂boundarySurfaceMeasure D := by
  intro g hg
  have hEtaG := (memBoundaryH12_cutoff_and_datum D eta g hg).1
  have hChiFMem := hKernel.2.2.1 f hf
  have hChiVal :
      boundaryZeroExtension D (cutoffBoundaryValue D chi.toFun f)
        =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f := by
    rw [boundaryZeroExtension_cutoff_value]
    filter_upwards [hSupport] with x hx
    by_cases hs : x∈S
    · rw [hChiS hs,one_mul]
    · rw [hx hs,mul_zero]
  have hChiEtaG :
      cutoffBoundaryValue D chi.toFun (cutoffBoundaryValue D eta.toFun g)=
        cutoffBoundaryValue D eta.toFun g := by
    apply boundary_cutoff_eq_of_one_on_support D chi.toFun _ hChiEta
    intro P hP
    refine ⟨subset_tsupport eta.toFun ?_,P.property⟩
    intro h0
    exact hP (by simp only [cutoffBoundaryValue,h0,zero_mul])
  have hResp := hKernel.2.2.2.2.1 (cutoffBoundaryValue D eta.toFun g) f hEtaG hf
  rw [hChiEtaG] at hResp
  have hBRep := hB.2.2.2.1
    (cutoffBoundaryValue D eta.toFun g) (cutoffBoundaryValue D eta.toFun g)
    (cutoffBoundaryValue D chi.toFun f) f hEtaG hEtaG hChiFMem hf
    Filter.EventuallyEq.rfl hChiVal
  have hBbarRep := hBbar.2.2.2.1
    (cutoffBoundaryValue D eta.toFun g) (cutoffBoundaryValue D eta.toFun g)
    (cutoffBoundaryValue D chi.toFun f) f hEtaG hEtaG hChiFMem hf
    Filter.EventuallyEq.rfl hChiVal
  rw [hBRep,hBbarRep] at hResp
  have hEq :
      (fun x => boundaryZeroExtension D (cutoffBoundaryValue D eta.toFun g) x*
        boundaryKernelReading D K f x)=
      (fun x => (eta x*boundaryKernelReading D K f x)*
        boundaryZeroExtension D g x) := by
    rw [boundaryZeroExtension_cutoff_value]
    funext x
    change (eta.toFun x*boundaryZeroExtension D g x)*boundaryKernelReading D K f x=
      (eta.toFun x*boundaryKernelReading D K f x)*boundaryZeroExtension D g x
    ring
  refine ⟨hResp.1.congr (.of_forall (congrFun hEq)),?_⟩
  rw [hB.1 f _ hf hEtaG,hBbar.1 f _ hf hEtaG]
  exact hResp.2.trans (integral_congr_ae (.of_forall (congrFun hEq)))

end PalomarPaper
end
