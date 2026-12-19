module
public import production_contract_full.BoundarySobolevSmoothingStatements
public import production_contract_full.BoundarySymbolComparisonStatements
/-! The source-only quantitative companion to the full regular-collar
comparison. The SAME variational background/form is selected before
comparison matrices. The SAME usual DN form is fixed before regions,
cutoffs and orders. The full rough one-sided and dual estimates and
ALL negative-to-positive bounds are explicit ordinary formulas. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false

def HasQuantitativeBoundaryComparison {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (O : Set (Space (m+1))) (eta0 : Space (m+1)→ℝ) : Prop :=
  HasClassicalBoundaryComparison D p gamma a B O eta0 ∧
  ∀ A : MatrixField (m+1),SmoothPositiveMatrix univ A →
    ∀ U : Set (Space (m+1)),IsOpen U →
      EqOn A (linearizedConductivity p gamma a)
        ((D.carrier : Set (Space (m+1)))∩U) →
    ∃ Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ,
      IsMatrixBoundaryForm D A Bbar ∧
      (∀ (atlas : SmoothBoundaryAtlas D) (Gamma0 G : Set (Space (m+1))),
        IsOpen G →
        closure Gamma0⊆frontier (D.carrier : Set (Space (m+1))) →
        closure Gamma0⊆G →
        frontier (D.carrier : Set (Space (m+1)))∩G⊆U∩O →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩G,a x≠0) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩G,eta0 x=1) →
        ∀ eta : SmoothTest (⊤ : Opens (Space (m+1))),
          tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆G →
          HasOneSidedBoundaryHNResponse D atlas B Bbar eta Gamma0) ∧
      ∀ (atlas : SmoothBoundaryAtlas D) (eta : SmoothTest (⊤ : Opens (Space (m+1)))),
        frontier (D.carrier : Set (Space (m+1)))∩tsupport eta.toFun⊆U∩O →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport eta.toFun,a x≠0) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport eta.toFun,eta0 x=1) →
        HasLocalizedBoundarySobolevExtensions D atlas B Bbar eta

def BoundarySobolevSmoothingComparison : Prop :=
  (∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D) (N : ℕ)
      (u : BoundaryHNRaw D A N),u∈boundaryHNSubmodule D A N ↔ IsBoundaryHNJet D A N u) ∧
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (_hn : 2 ≤ m+1)
    (p : ℝ) (_hp : 1 < p) (_hne : p≠2)
    (gamma : Space (m+1) → ℝ) (_hgamma : SmoothPositiveWeight D.carrier gamma)
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ),
    SmoothBoundaryFunction D f →
    ∃ f0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      (∀ P : frontier (D.carrier : Set (Space (m+1))),f0 P=f P) ∧
      ∀ (u : Space (m+1) → ℝ) (a0 : Space (m+1) → Space (m+1)),
        IsWeakSolution D.carrier p gamma u a0 →
        SameTrace D.carrier p u f0.toFun a0 (gradient f0.toFun) →
        ∃ w : Space (m+1) → ℝ,
          VariationalBackground D p gamma f0.toFun u a0 w ∧
          (∀ P : frontier (D.carrier : Set (Space (m+1))),w P=f P) ∧
          if 2 < p then
            ∃ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
              (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
              HasFullWeightedBoundaryVariation D p gamma f0.toFun (gradient w) B ∧
              HasQuantitativeBoundaryComparison D p gamma (gradient w) B Set.univ (fun _=>1)
          else
            ∀ O : Set (Space (m+1)),IsOpen O → ∀ delta : ℝ,0<delta →
              (∀ x∈(D.carrier : Set (Space (m+1)))∩O,delta≤‖gradient w x‖) →
              ∀ eta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
                tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O →
                ∃ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
                  (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
                  HasLocalizedSingularBoundaryVariation D p gamma f0.toFun
                    (gradient w) O eta.toFun B ∧
                  HasQuantitativeBoundaryComparison D p gamma (gradient w) B O eta.toFun

end PalomarPaper
end
