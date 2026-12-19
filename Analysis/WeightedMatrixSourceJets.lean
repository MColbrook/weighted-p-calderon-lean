module

public import WeightedMatrixSourceCLM

/-! True density-weighted compact smooth source to ORIGINAL classical word CLM and derived finite-seminorm bound for the actual matrix solve. Codex AI; actual source/Morrey and supported multiplier constructions reused. -/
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

theorem exists_weightedMatrixSource_classical_word_CLM
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n (⊤ : ENNReal) (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E))
    (b : List (Fin n)) (x : E) (hx : x ∈ (Ω : Set E)) :
    ∃ J : 𝓓_{L}(E,ℝ) →L[ℝ] ℝ,
      ∀ (f : 𝓓_{L}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (Ω : Set E) →
        v =ᵐ[domainMeasure n (Ω : Set E)]
          (weightedMatrixSourceValueCLM Ω hn hΩb A hA U L hLU ρ hρ f : E → ℝ) →
        J f = PDE.iteratedPartialDeriv b v x := by
  obtain ⟨J,hJ⟩ := exists_matrixSource_supported_word_CLM Ω hn hΩb A hA a ha hArep L b x hx
  refine ⟨J.comp (localSupportedTestMultiplier hn U L hLU ρ hρ),?_⟩
  intro f v hv hrep
  apply hJ (localSupportedTestMultiplier hn U L hLU ρ hρ f) v hv
  change v =ᵐ[domainMeasure n (Ω : Set E)]
    (wkpBaseCoordinateCLM ((matrixDirichletSource hn hΩb A hA
      (nativeCompactTestSource (Ω : Set E) (TestFunction.ofSupportedIn
        (show (L : Set E) ⊆ (⊤ : Opens E) by simp)
        (localSupportedTestMultiplier hn U L hLU ρ hρ f)))).val) : E → ℝ)
  rw [← weightedSupportedSourceLpCLM_eq_native Ω hn hΩb U L hLU ρ hρ f]
  exact hrep

theorem exists_weightedMatrixSource_classical_word_seminorm_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n (⊤ : ENNReal) (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E))
    (b : List (Fin n)) (x : E) (hx : x ∈ (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓓_{L}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (Ω : Set E) →
        v =ᵐ[domainMeasure n (Ω : Set E)]
          (weightedMatrixSourceValueCLM Ω hn hΩb A hA U L hLU ρ hρ f : E → ℝ) →
        ‖PDE.iteratedPartialDeriv b v x‖ ≤
          C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f) := by
  obtain ⟨J,hJ⟩ := exists_weightedMatrixSource_classical_word_CLM
    Ω hn hΩb A hA a ha hArep U L hLU ρ hρ b x hx
  obtain ⟨r,C,hC,hbound⟩ := exists_supported_CLM_order_seminorm_bound L J
  refine ⟨r,C,hC,?_⟩
  intro f v hv hrep
  rw [← hJ f v hv hrep]
  exact hbound f

end WeightedCalderon.DistributionRegularity
end
