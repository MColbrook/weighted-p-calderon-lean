module
public import production_contract_full.VariationalBoundaryVocabulary
/-! Literal affine-class and projected minimum cost identities. The weighted
field is fixed by its actual L2 representative; no alternative lift or
minimizer certificate is silently chosen. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem weightedAffineClass_mem_iff {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a hH : Space n → Space n)
    (G : Lp (Space n) 2 (domainMeasure Ω))
    (hG : (G : Space n → Space n) =ᵐ[domainMeasure Ω]
      fun x => linearizedSqrtAction p (γ x) (a x) (hH x))
    (z : Lp (Space n) 2 (domainMeasure Ω)) :
    z∈weightedAffineClass Ω p γ a hH ↔ z-G∈weightedGradientSpace Ω p γ a := by
  constructor
  · rintro ⟨G',hG',hz⟩
    have he : G'=G := Lp.ext (hG'.trans hG.symm)
    simpa only [he] using hz
  · intro hz
    exact ⟨G,hG,hz⟩

theorem isWeightedAffineMinimizer_iff {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a hH : Space n → Space n)
    (G : Lp (Space n) 2 (domainMeasure Ω))
    (hG : (G : Space n → Space n) =ᵐ[domainMeasure Ω]
      fun x => linearizedSqrtAction p (γ x) (a x) (hH x))
    (r : Lp (Space n) 2 (domainMeasure Ω)) :
    IsWeightedAffineMinimizer Ω p γ a hH r ↔
      r-G∈weightedGradientSpace Ω p γ a ∧
      ∀ z : Lp (Space n) 2 (domainMeasure Ω),
        z-G∈weightedGradientSpace Ω p γ a →
        ‖r‖^2 ≤ ‖z‖^2 ∧ (‖z‖^2=‖r‖^2 ↔ z=r) := by
  simp only [IsWeightedAffineMinimizer,weightedAffineClass_mem_iff Ω p γ a hH G hG]

theorem weightedBoundaryCost_eq_of_minimizer {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a hH : Space n → Space n)
    (r : Lp (Space n) 2 (domainMeasure Ω))
    (hr : IsWeightedAffineMinimizer Ω p γ a hH r) :
    weightedBoundaryCost Ω p γ a hH=‖r‖^2 := by
  have hLeast : IsLeast {q : ℝ | ∃ z∈weightedAffineClass Ω p γ a hH,q=‖z‖^2} (‖r‖^2) := by
    refine ⟨⟨r,hr.1,rfl⟩,?_⟩
    rintro q ⟨z,hz,rfl⟩
    exact (hr.2 z hz).1
  exact hLeast.csInf_eq

end PalomarPaper
end
