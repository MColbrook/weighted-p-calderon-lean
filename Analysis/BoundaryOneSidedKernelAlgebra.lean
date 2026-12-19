module
public import FullPaperBoundaryKernelSourceBridge
public import SourceExtension
/-! One-sided localization without shrinking the given input support.
This is exact algebra of the SAME two-sided kernel of a symmetric form.
A larger auxiliary cutoff is one on the full fixed source region and
on the output cutoff; it disappears from the actual response equation.
Codex AI. Actual H12 cutoff and surface measure
bridges, and the attributed smooth plateau construction, are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem boundaryZeroExtension_cutoff_value {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (eta : Space (m+1) → ℝ)
    (g : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    boundaryZeroExtension D (cutoffBoundaryValue D eta g)=
      fun x => eta x*boundaryZeroExtension D g x := by
  classical
  funext x
  by_cases hx : x∈frontier (D.carrier : Set (Space (m+1)))
  · simp only [boundaryZeroExtension,dif_pos hx,cutoffBoundaryValue]
  · simp only [boundaryZeroExtension,dif_neg hx,mul_zero]

theorem boundary_cutoff_eq_of_one_on_support {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (chi : Space (m+1) → ℝ)
    (S : Set (Space (m+1)))
    (hChi : EqOn chi (fun _ => 1) S)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hSupport : ∀ P,f P≠0 → (P : Space (m+1))∈S) :
    cutoffBoundaryValue D chi f=f := by
  funext P
  by_cases hz : f P=0
  · simp only [cutoffBoundaryValue,hz,mul_zero]
  · exact (congrArg (fun q : ℝ => q*f P) (hChi (hSupport P hz))).trans (one_mul _)

theorem one_sided_boundary_kernel_response {m : ℕ}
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
    (hSupport : ∀ P,f P≠0 → (P : Space (m+1))∈S) :
    ∀ g,MemBoundaryH12 D g →
      Integrable (fun x => (eta x*boundaryKernelReading D K f x)*
        boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
      B f (cutoffBoundaryValue D eta.toFun g)-
        Bbar f (cutoffBoundaryValue D eta.toFun g)=
          ∫ x,(eta x*boundaryKernelReading D K f x)*
            boundaryZeroExtension D g x ∂boundarySurfaceMeasure D := by
  intro g hg
  have hEtaG := (memBoundaryH12_cutoff_and_datum D eta g hg).1
  have hChiF := boundary_cutoff_eq_of_one_on_support D chi.toFun S hChiS f hSupport
  have hChiEtaG :
      cutoffBoundaryValue D chi.toFun (cutoffBoundaryValue D eta.toFun g)=
        cutoffBoundaryValue D eta.toFun g := by
    apply boundary_cutoff_eq_of_one_on_support D chi.toFun _ hChiEta
    intro P hP
    refine ⟨subset_tsupport eta.toFun ?_,P.property⟩
    intro h0
    exact hP (by simp only [cutoffBoundaryValue,h0,zero_mul])
  have hResp := hKernel.2.2.2.2.1 (cutoffBoundaryValue D eta.toFun g) f hEtaG hf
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
  calc
    B f (cutoffBoundaryValue D eta.toFun g)-
        Bbar f (cutoffBoundaryValue D eta.toFun g)=
      B (cutoffBoundaryValue D eta.toFun g) f-
        Bbar (cutoffBoundaryValue D eta.toFun g) f := by
          rw [hB.1 f _ hf hEtaG,hBbar.1 f _ hf hEtaG]
    _ = ∫ x,boundaryZeroExtension D (cutoffBoundaryValue D eta.toFun g) x*
        boundaryKernelReading D K f x ∂boundarySurfaceMeasure D := by
          simpa only [hChiF,hChiEtaG] using hResp.2
    _ = _ := integral_congr_ae (.of_forall (congrFun hEq))

theorem exists_auxiliary_cutoff_for_fixed_boundary_region {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (Gamma0 G : Set (Space (m+1))) (hG : IsOpen G)
    (hGamma0 : closure Gamma0⊆frontier (D.carrier : Set (Space (m+1))))
    (hGamma0G : closure Gamma0⊆G)
    (eta : SmoothTest (⊤ : Opens (Space (m+1))))
    (hEtaG : tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆G) :
    ∃ chi : SmoothTest (⊤ : Opens (Space (m+1))),
      tsupport chi.toFun⊆G ∧
      EqOn chi.toFun (fun _ => 1) (closure Gamma0) ∧
      EqOn chi.toFun (fun _ => 1)
        (tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))) := by
  have hFrontCompact : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hC0 : IsCompact (closure Gamma0) :=
    hFrontCompact.of_isClosed_subset isClosed_closure hGamma0
  have hCE : IsCompact (tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))) :=
    eta.hasCompactSupport.of_isClosed_subset
      ((isClosed_tsupport eta.toFun).inter isClosed_frontier) inter_subset_left
  obtain ⟨rho,V,hRho,hRhoC,hRhoG,hV,hCV,hVG,hOne,hRange⟩ :=
    Extension.exists_cutoff_one_near_compact
      (closure Gamma0∪(tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))))
      G (hC0.union hCE) hG (union_subset hGamma0G hEtaG)
  let chi : SmoothTest (⊤ : Opens (Space (m+1))) :=
    ⟨rho,hRho,hRhoC,subset_univ _⟩
  exact ⟨chi,hRhoG,fun x hx => hOne (hCV (Or.inl hx)),
    fun x hx => hOne (hCV (Or.inr hx))⟩

end PalomarPaper
end
