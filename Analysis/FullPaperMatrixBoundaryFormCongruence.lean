module
public import FullPaperMatrixBoundaryFormSourceBridge
/-! Full rough boundary forms are invariant under equality on the genuine
H1/2 carrier. No equality for arbitrary non-Sobolev representatives is needed.
Codex AI; actual full fractional carrier and graph trace are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem boundedH12Form_congr {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (atlas : SmoothBoundaryAtlas D)
    (B C : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsBoundedSymmetricBoundaryH12Form D atlas B)
    (hEq : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → C f g=B f g) :
    IsBoundedSymmetricBoundaryH12Form D atlas C := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f g hf hg
    rw [hEq f g hf hg,hEq g f hg hf]
    exact hB.1 f g hf hg
  · intro f g h hf hg hh
    have hfg := (memBoundaryH12_add_and_datum D f g hf hg).1
    constructor
    · rw [hEq (f+g) h hfg hh,hEq f h hf hh,hEq g h hg hh]
      exact (hB.2.1 f g h hf hg hh).1
    · rw [hEq h (f+g) hh hfg,hEq h f hh hf,hEq h g hh hg]
      exact (hB.2.1 f g h hf hg hh).2
  · intro c f g hf hg
    have hcf := (memBoundaryH12_smul_and_datum D c f hf).1
    have hcg := (memBoundaryH12_smul_and_datum D c g hg).1
    constructor
    · rw [hEq (c • f) g hcf hg,hEq f g hf hg]
      exact (hB.2.2.1 c f g hf hg).1
    · rw [hEq f (c • g) hf hcg,hEq f g hf hg]
      exact (hB.2.2.1 c f g hf hg).2
  · intro f f' g g' hf hf' hg hg' hff hgg
    rw [hEq f g hf hg,hEq f' g' hf' hg']
    exact hB.2.2.2.1 f f' g g' hf hf' hg hg' hff hgg
  · obtain ⟨c,hc,hBound⟩ := hB.2.2.2.2
    refine ⟨c,hc,?_⟩
    intro f g hf hg
    rw [hEq f g hf hg]
    exact hBound f g hf hg

theorem isMatrixBoundaryForm_congr {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : MatrixField (m+1))
    (B C : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsMatrixBoundaryForm D A B)
    (hEq : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → C f g=B f g) :
    IsMatrixBoundaryForm D A C := by
  obtain ⟨hBound,T,hT,hStates⟩ := hB
  refine ⟨fun atlas => boundedH12Form_congr D atlas B C (hBound atlas) hEq,
    T,hT,?_⟩
  intro f hf
  obtain ⟨U,hTrace,hWeak,hUnique,hEnergy⟩ := hStates f hf
  refine ⟨U,hTrace,hWeak,hUnique,?_⟩
  intro g hg V hV
  obtain ⟨hi,he⟩ := hEnergy g hg V hV
  exact ⟨hi,(hEq f g hf hg).trans he⟩

end PalomarPaper
end
