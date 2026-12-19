module
public import FullPaperWeightedAffineMinimumBridge
public import HilbertBoundaryForm
/-! The actual closed Hilbert projection has the literal pure affine minimum,
and its projected boundary form has exactly the pure weighted cost.
This numerical identification preserves the same space and lift, rather than
postulating equality of unrelated forms. Codex AI;
the attributed actual Hilbert projection/minimum is reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem projected_weighted_affine_minimizer {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a hH : Space n → Space n)
    (M : ClosedSubmodule ℝ (Lp (Space n) 2 (domainMeasure Ω)))
    (hM : M.toSubmodule=weightedGradientSpace Ω p γ a)
    (G : Lp (Space n) 2 (domainMeasure Ω))
    (hG : (G : Space n → Space n) =ᵐ[domainMeasure Ω]
      fun x => linearizedSqrtAction p (γ x) (a x) (hH x)) :
    IsWeightedAffineMinimizer Ω p γ a hH (HilbertAffine.residualProjection M G) := by
  apply (isWeightedAffineMinimizer_iff Ω p γ a hH G hG _).mpr
  constructor
  · rw [←hM]
    exact HilbertAffine.residualProjection_mem M G
  · intro z hz
    have hz0 : z-G∈M := by
      change z-G∈M.toSubmodule
      rw [hM]
      exact hz
    have hMin := HilbertAffine.residualProjection_minimal M G z hz0
    refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hMin.1,?_⟩
    constructor
    · intro he
      apply hMin.2.mp
      exact le_antisymm
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le) hMin.1
    · intro he
      rw [he]

theorem projected_boundary_form_eq_weightedBoundaryCost
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a hH : Space n → Space n)
    (M : ClosedSubmodule ℝ (Lp (Space n) 2 (domainMeasure Ω)))
    (hM : M.toSubmodule=weightedGradientSpace Ω p γ a)
    (L : X →L[ℝ] Lp (Space n) 2 (domainMeasure Ω)) (Φ : X)
    (hL : (L Φ : Space n → Space n) =ᵐ[domainMeasure Ω]
      fun x => linearizedSqrtAction p (γ x) (a x) (hH x)) :
    HilbertBoundary.projectedBoundaryForm M L Φ Φ=weightedBoundaryCost Ω p γ a hH := by
  have hr := projected_weighted_affine_minimizer Ω p γ a hH M hM (L Φ) hL
  have hCost := weightedBoundaryCost_eq_of_minimizer Ω p γ a hH _ hr
  have hSelf : HilbertBoundary.projectedBoundaryForm M L Φ Φ=
      ‖HilbertAffine.residualProjection M (L Φ)‖^2 := by
    simpa only [HilbertBoundary.projectedBoundaryForm,ContinuousLinearMap.comp_apply] using!
      (HilbertBoundary.boundaryForm_self ((HilbertAffine.residualProjection M).comp L) Φ)
  exact hSelf.trans hCost.symm

end PalomarPaper
end
