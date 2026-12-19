module

public import NativeH1SourceDistribution
public import MatrixSmoothTestGlobal

/-! Subtract the ACTUAL native matrix Dirichlet solve of a compact smooth
forcing from a genuine native distribution with that forcing law. The residual
is PROVED harmonic by actual weak-to-distribution conversion and the real L2
source representative. No residual equation or smoothness certificate.
Codex AI, with prior native inverse/pairing and Mathlib linear
distribution calculus and their preserved attributions. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem matrixSourceResidual_harmonic
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (φ : 𝓓((⊤ : Opens E),ℝ)) (T : 𝓓'(Ω,ℝ))
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) =
      ∫ x, φ x * ψ x ∂volume.restrict (Ω : Set E)) :
    ∀ ψ : 𝓓(Ω,ℝ),
      (T - Distribution.ofFun Ω
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA
            (nativeCompactTestSource (Ω : Set E) φ)).val) : E → ℝ)
        (volume.restrict (Ω : Set E)) ⊤)
          (matrixTestOperator a ha Ω ψ) = 0 := by
  let F := nativeCompactTestSource (Ω : Set E) φ
  let u := (matrixDirichletSource hn hΩb A hA F).val
  have hu : IsInteriorWeakDivergenceSolution A F u :=
    matrixDirichletSource_interiorWeak Ω hn hΩb A hA F
  intro ψ
  change T (matrixTestOperator a ha Ω ψ) -
    (Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤) (matrixTestOperator a ha Ω ψ) = 0
  rw [hT ψ,nativeH1_matrix_source_distribution_action Ω A a ha hs hArep F u hu ψ]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards [nativeCompactTestSource_ae (Ω : Set E) φ] with x hx
  rw [hx]

end WeightedCalderon.DistributionRegularity
end
