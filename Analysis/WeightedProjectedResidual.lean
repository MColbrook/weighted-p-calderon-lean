module

public import WeightedMatrixSourceCLM
public import UniformProjectedResidual
public import SmoothPoissonResidual

/-! ACTUAL projected distribution minus the constructed density-weighted matrix inverse, with derived uniform finite-order budget and proved harmonicity from the literal source equation. The source equation is a genuine PDE hypothesis here; its metric-Green discharge is a separate application. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def weightedProjectedResidual
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (S U : Opens E) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (f : 𝓓_{L}(E,ℝ)) : 𝓓'(Ω,ℝ) :=
  restrictedMultipliedTensorProjection hn S U Ω T w hw (TestFunction.ofSupportedIn hLU f) -
    Distribution.ofFun Ω
      (weightedMatrixSourceValueCLM Ω hn hΩb A hA U L hLU ρ hρ f : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤

theorem exists_uniform_weightedProjectedResidual_finite_order_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (S U : Opens E) (hΩS : Ω ≤ S) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKΩ : (K : Set E) ⊆ (Ω : Set E))
    (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓓_{L}(E,ℝ),
      nativeFiniteOrderBound Ω K hKΩ r
        (weightedProjectedResidual Ω hn hΩb A hA S U T L hLU ρ hρ w hw f)
        (C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)) :=
  exists_uniform_projected_residual_finite_order_bound hn S U Ω hΩS hΩb T K hKΩ L hLU w hw
    (weightedMatrixSourceValueCLM Ω hn hΩb A hA U L hLU ρ hρ)

theorem weightedProjectedResidual_harmonic
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[domainMeasure n (Ω : Set E)] a i j)
    (S U : Opens E) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (f : 𝓓_{L}(E,ℝ))
    (hforce : ∀ ψ : 𝓓(Ω,ℝ),
      restrictedMultipliedTensorProjection hn S U Ω T w hw (TestFunction.ofSupportedIn hLU f)
        (matrixTestOperator a ha Ω ψ) =
        ∫ x, (f x*ρ x)*ψ x ∂volume.restrict (Ω : Set E)) :
    ∀ ψ : 𝓓(Ω,ℝ),
      weightedProjectedResidual Ω hn hΩb A hA S U T L hLU ρ hρ w hw f
        (matrixTestOperator a ha Ω ψ) = 0 := by
  let φ := TestFunction.ofSupportedIn
    (show (L : Set E) ⊆ (⊤ : Opens E) by simp)
    (localSupportedTestMultiplier hn U L hLU ρ hρ f)
  have he (x : E) : φ x = f x*ρ x :=
    localSupportedTestMultiplier_apply hn U L hLU ρ hρ f x
  have hF : ∀ ψ : 𝓓(Ω,ℝ),
      restrictedMultipliedTensorProjection hn S U Ω T w hw (TestFunction.ofSupportedIn hLU f)
        (matrixTestOperator a ha Ω ψ) =
        ∫ x, φ x*ψ x ∂volume.restrict (Ω : Set E) := by
    intro ψ
    rw [hforce ψ]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      change (f x*ρ x)*ψ x = φ x*ψ x
      rw [he]))
  intro ψ
  change (restrictedMultipliedTensorProjection hn S U Ω T w hw (TestFunction.ofSupportedIn hLU f) -
    Distribution.ofFun Ω
      (wkpBaseCoordinateCLM ((matrixDirichletSource hn hΩb A hA
        (weightedSupportedSourceLpCLM Ω hn hΩb U L hLU ρ hρ f)).val) : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤) (matrixTestOperator a ha Ω ψ) = 0
  rw [weightedSupportedSourceLpCLM_eq_native]
  exact matrixSourceResidual_harmonic Ω hn hΩb A hA a ha hs hArep φ _ hF ψ

end WeightedCalderon.DistributionRegularity
end
