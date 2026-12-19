module
public import production_contract_full.BoundaryKernelVocabulary
/-! The same smooth kernel and output functions survive full rough form
identification. Equality is needed only on genuine H^(1/2) data, including
the proved cutoff data. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false
theorem hasSmoothBoundaryKernelDifference_of_eq_on_H12 {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (B Bbar C Cbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (theta : Space (m+1)→ℝ) (K : Space (m+1)×Space (m+1)→ℝ)
    (hB : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → B f g=C f g)
    (hBbar : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → Bbar f g=Cbar f g)
    (hC : HasSmoothBoundaryKernelDifference D C Cbar theta K) :
    HasSmoothBoundaryKernelDifference D B Bbar theta K := by
  rcases hC with ⟨hK,hKc,hCut,hInner,hOuter,hSmooth⟩
  refine ⟨hK,hKc,hCut,hInner,?_,?_⟩
  · intro f g hf hg
    refine ⟨(hOuter f g hf hg).1,?_⟩
    rw [hB _ _ (hCut f hf) (hCut g hg),hBbar _ _ (hCut f hf) (hCut g hg)]
    exact (hOuter f g hf hg).2
  · intro f hf
    obtain ⟨u,hu,hRead⟩ := hSmooth f hf
    refine ⟨u,hu,?_⟩
    intro g hg
    refine ⟨(hRead g hg).1,?_⟩
    rw [hB _ _ (hCut f hf) (hCut g hg),hBbar _ _ (hCut f hf) (hCut g hg)]
    exact (hRead g hg).2
end PalomarPaper
end
