module
public import FullHolderZeroMatrixOperatorApplication
public import Mathlib.MeasureTheory.Measure.Basic
/-! Pure scalar-AE realization and operator action give the same actual
zero-boundary matrix solution. Generic metric X and measure keep native
Sobolev instances out of all Holder graph operations. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open MeasureTheory Filter
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

theorem exists_holderZeroMatrix_solution_of_scalar_ae_realization
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (α : ℝ)
    (B : Set X) (Ar dAr : Fin n → Fin n → HolderScalar X α)
    (target : HolderScalar X α)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (raw : EuclideanSpace ℝ (Fin n) → ℝ)
    (hRealize : ∃ Z : fullHolder2ZeroBoundary X n r Ω hΩ α B,
      (fun x => holderScalarValue X Z.val.val.1 (r x))=ᵐ[μ] raw)
    (hAction : ∀ f : FullHolder2 X n r Ω hΩ α,
      ((fun x => holderScalarValue X f.val.1 (r x))=ᵐ[μ] raw) →
      holderMatrixDivergenceCLM X n r Ω hΩ α Ar dAr f=target) :
    ∃ Z : fullHolder2ZeroBoundary X n r Ω hΩ α B,
      holderZeroMatrixDivergenceCLM X n r Ω hΩ α B Ar dAr Z=target := by
  obtain ⟨Z,hZ⟩ := hRealize
  exact ⟨Z,(holderZeroMatrixDivergenceCLM_apply
    X n r Ω hΩ α B Ar dAr Z).trans (hAction Z.val hZ)⟩

end WeightedCalderon.HolderBanach
end
