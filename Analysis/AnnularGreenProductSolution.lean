module
public import AnnularGreenCross

/-! Actual same-metric product equation from the proved annular harmonic laws.
This is the direct componentwise product-solution construction used in the pinned
BSD-3-Clause OpenAICalderon ProductAffineChart argument, without column L1.
AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set
open scoped ContDiff
variable {n : ℕ}

theorem AnnularGreenGerm.productSolution
    {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    (hg : SmoothMetric Ω g) {G : X n × X n → ℝ}
    (hG : AnnularGreenGerm Ω g G) :
    ProductSolutionOn g g (OffDiagonal Ω) G := by
  refine ⟨hG.1,?_,?_⟩
  · intro q hq
    exact (hG.harmonic_left hΩ hg hq.2.1).2 q.1 ⟨hq.1,hq.2.2⟩
  · intro q hq
    exact (hG.harmonic_right hΩ hg hq.1).2 q.2 ⟨hq.2.1,hq.2.2.symm⟩

end WeightedCalderon.GreenSource
end
