module

public import ActualMatrixSourceJetMap
public import LocalSupportedTestMultiplier

/-! Genuine density-weighted compact sources and the ACTUAL matrix inverse value CLM. Every source has a constructed true smooth reading. No source/inverse/continuity or regularity certificate is supplied. Codex AI; attributed matrix, supported Sobolev and multiplier constructions reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ContDiff Distributions Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def weightedSupportedSourceLpCLM
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E)) :
    𝓓_{L}(E,ℝ) →L[ℝ] DerivLp n 2 (Ω : Set E) := by
  letI : IsFiniteMeasure (domainMeasure n (Ω : Set E)) :=
    isFiniteMeasure_domainMeasure_of_isBounded hΩb
  exact (supportedTestDerivativeLpCLM (Ω : Set E) L []).comp
    (localSupportedTestMultiplier hn U L hLU ρ hρ)

theorem weightedSupportedSourceLpCLM_eq_native
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E)) (f : 𝓓_{L}(E,ℝ)) :
    weightedSupportedSourceLpCLM Ω hn hΩb U L hLU ρ hρ f =
      nativeCompactTestSource (Ω : Set E) (TestFunction.ofSupportedIn
        (show (L : Set E) ⊆ (⊤ : Opens E) by simp)
        (localSupportedTestMultiplier hn U L hLU ρ hρ f)) := by
  letI : IsFiniteMeasure (domainMeasure n (Ω : Set E)) :=
    isFiniteMeasure_domainMeasure_of_isBounded hΩb
  let g := localSupportedTestMultiplier hn U L hLU ρ hρ f
  let φ := TestFunction.ofSupportedIn
    (show (L : Set E) ⊆ (⊤ : Opens E) by simp) g
  apply Lp.ext
  have he : (weightedSupportedSourceLpCLM Ω hn hΩb U L hLU ρ hρ f : E → ℝ)
      =ᵐ[domainMeasure n (Ω : Set E)] (φ : E → ℝ) := by
    change (supportedTestDerivativeLpCLM (Ω : Set E) L [] g : E → ℝ)
      =ᵐ[domainMeasure n (Ω : Set E)] (g : E → ℝ)
    simpa only [PDE.iteratedPartialDeriv] using
      supportedTestDerivativeLpCLM_ae (Ω : Set E) L [] g
  exact he.trans (nativeCompactTestSource_ae (Ω : Set E) φ).symm

def weightedMatrixSourceValueCLM
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n (⊤ : ENNReal) (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E)) :
    𝓓_{L}(E,ℝ) →L[ℝ] DerivLp n 2 (Ω : Set E) :=
  wkpBaseCoordinateCLM.comp ((h10SubtypeL.comp
    (matrixDirichletSource hn hΩb A hA)).comp
      (weightedSupportedSourceLpCLM Ω hn hΩb U L hLU ρ hρ))

theorem weightedMatrixSourceValueCLM_exists_smooth
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n (⊤ : ENNReal) (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (U : Opens E) (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (U : Set E)) (f : 𝓓_{L}(E,ℝ)) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (Ω : Set E) ∧
      v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
        (weightedMatrixSourceValueCLM Ω hn hΩb A hA U L hLU ρ hρ f : E → ℝ) := by
  let φ := TestFunction.ofSupportedIn
    (show (L : Set E) ⊆ (⊤ : Opens E) by simp)
    (localSupportedTestMultiplier hn U L hLU ρ hρ f)
  obtain ⟨v,hv,hrep⟩ := matrixSource_exists_smooth_test_global
    Ω hn hΩb A hA a ha hArep φ
  refine ⟨v,hv,?_⟩
  change v =ᵐ[domainMeasure n (Ω : Set E)]
    (wkpBaseCoordinateCLM ((matrixDirichletSource hn hΩb A hA
      (weightedSupportedSourceLpCLM Ω hn hΩb U L hLU ρ hρ f)).val) : E → ℝ)
  rw [weightedSupportedSourceLpCLM_eq_native]
  exact hrep

end WeightedCalderon.DistributionRegularity
end
