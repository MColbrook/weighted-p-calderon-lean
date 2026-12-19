module

public import SupportedMatrixSourceJets
public import MatrixSmoothTestGlobal

/-! Constructed actual smooth readings and a genuine continuous source-to-classical-jet map. Codex AI; attributed matrix inverse, Sobolev and Morrey foundations reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_matrixSource_supported_classical_word_CLM
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (b : List (Fin n)) (x : E) (hx : x ∈ (Ω : Set E)) :
    ∃ J : 𝓓_{K}(E,ℝ) →L[ℝ] ℝ,
      ∀ φ : 𝓓_{K}(E,ℝ), ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (Ω : Set E) ∧
        v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA
              (nativeCompactTestSource (Ω : Set E)
                (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ))).val) : E → ℝ) ∧
        J φ = PDE.iteratedPartialDeriv b v x := by
  obtain ⟨J,hJ⟩ := exists_matrixSource_supported_word_CLM Ω hn hΩb A hA a ha hArep K b x hx
  refine ⟨J,?_⟩
  intro φ
  let φg := TestFunction.ofSupportedIn
    (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ
  obtain ⟨v,hv,hrep⟩ := matrixSource_exists_smooth_test_global
    Ω hn hΩb A hA a ha hArep φg
  exact ⟨v,hv,hrep,hJ φ v hv hrep⟩

end WeightedCalderon.DistributionRegularity
end
