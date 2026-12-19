module
public import FullHolderMatrixDivergenceLinearOperator
public import ActualRealBanachMapInvertible
/-! Infer the actual full-jet Banach instances in the light generic metric
context, then reuse the pinned Banach inverse proof. Native callers only
supply actual injectivity and surjectivity of this SAME operator. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem holderZeroMatrixDivergenceCLM_isInvertible_of_bijective
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (α : ℝ)
    (B : Set X) (Ar dAr : Fin n → Fin n → HolderScalar X α)
    (hInjective : Function.Injective
      (holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr))
    (hSurjective : Function.Surjective
      (holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr)) :
    (holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr).IsInvertible := by
  exact actual_real_banach_map_isInvertible_of_bijective
    (E := fullHolder2ZeroBoundary X n r Ω hΩ α B) (F := HolderScalar X α)
    (holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr) hInjective hSurjective

end WeightedCalderon.HolderBanach
end
