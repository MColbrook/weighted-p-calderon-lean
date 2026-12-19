module
public import production_contract_full.WeightedGreenSourceStatements
import Mathlib.Tactic
/-! Local equality of the literal coefficient transfers every raw H01 weak
solution and its uniqueness without changing the source kernel. Full matrix
kernel properties for the target coefficient are retained explicitly.
Mathlib AE integral equality and the pure raw weak-form definitions reused.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isMatrixWeakSolution_congr_matrix {n : ℕ}
    (Ω : Opens (Space n)) (A B : MatrixField n)
    (hAB : EqOn A B (Ω : Set (Space n)))
    (f u : Space n→ℝ) (g : Space n→Space n) :
    IsMatrixWeakSolution Ω A f u g ↔ IsMatrixWeakSolution Ω B f u g := by
  have hPair (h : Space n→Space n) :
      (matrixPairDensity A g h) =ᵐ[domainMeasure Ω] (matrixPairDensity B g h) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp only [matrixPairDensity,hAB hx]
  constructor
  · intro hA
    refine ⟨hA.1,?_⟩
    intro φ hφ hM hz
    obtain ⟨hi,hl,he⟩ := hA.2 φ hφ hM hz
    exact ⟨hi.congr (hPair hφ),hl,(integral_congr_ae (hPair hφ)).symm.trans he⟩
  · intro hB
    refine ⟨hB.1,?_⟩
    intro φ hφ hM hz
    obtain ⟨hi,hl,he⟩ := hB.2 φ hφ hM hz
    exact ⟨hi.congr (hPair hφ).symm,hl,(integral_congr_ae (hPair hφ)).trans he⟩

theorem isDirichletMatrixKernel_of_coefficient_eq {n : ℕ}
    (Ω : Opens (Space n)) (A B : MatrixField n)
    (hAB : EqOn A B (Ω : Set (Space n))) (G : Space n×Space n→ℝ)
    (hG : IsDirichletMatrixKernel Ω A G)
    (hProps : MatrixKernelProperties Ω B G (kernelDistribution Ω G)) :
    IsDirichletMatrixKernel Ω B G := by
  refine ⟨hProps,?_⟩
  intro φ
  obtain ⟨U,hU,hUnique,hRead⟩ := hG.2 φ
  refine ⟨U,(isMatrixWeakSolution_congr_matrix Ω A B hAB φ
    (h01Base U) (h01Gradient U)).mp hU,?_,hRead⟩
  intro V hV
  exact hUnique V ((isMatrixWeakSolution_congr_matrix Ω A B hAB φ
    (h01Base V) (h01Gradient V)).mpr hV)

end PalomarPaper
end
