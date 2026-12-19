module
public import FullHolderMatrixDivergenceLinearOperator
/-! Opaque application identity for the actual closed-subspace matrix map.
This light equality keeps the zero-boundary restriction out of later
native Sobolev elaboration. The map and carrier are unchanged. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
universe u
theorem holderZeroMatrixDivergenceCLM_apply
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (α : ℝ)
    (B : Set X) (Ar dAr : Fin n → Fin n → HolderScalar X α)
    (f : fullHolder2ZeroBoundary X n r Ω hΩ α B) :
    holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr f =
      holderMatrixDivergenceCLM X n r Ω hΩ α Ar dAr f.val := rfl
end WeightedCalderon.HolderBanach
end
