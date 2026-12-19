module

public import MatrixSourceErrorBounds
public import SmoothMatrixTests
public import RestrictedJetNormBound

/-! A genuine arbitrary distribution's actual cutoff error is bounded by the
ORIGINAL L2 source norm. Its finite order is derived from continuity, its actual
annular test is constructed, and true matrix-source annular regularity supplies
all required jets. The resulting constant precedes all sources/readings.
This still does not assert that a harmonic distribution itself is L2: the next
source-state cutoff assembly must supply its true smooth source representatives.
AI-author Codex AI; prior proved generic elliptic, Mathlib
native distribution and finite-Pi/BCF foundations retain their attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def annularMatrixErrorTest (L : Compacts E)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (W : Set E) (hW : IsOpen W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E))
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) : 𝓓_{L}(E,ℝ) :=
  ⟨matrixCutoffError a χ b,matrixCutoffError_contDiff a ha χ b hχ hb,
    fun x hx => image_eq_zero_of_notMem_tsupport (fun hs =>
      hx (hAnnulus (matrixCutoffError_tsupport_subset_annulus a χ b W hW hχW hs)))⟩

 theorem exists_distribution_matrixSource_cutoffError_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E))
    (W : Set E) (hW : IsOpen W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E))
    (T : 𝓓'(Ω,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : SourceBanach.supportedL2Subspace
          (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E))
        (b : E → ℝ) (hb : ContDiff ℝ ∞ b),
        b =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) →
        ‖T (matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb)‖ ≤ C*‖F‖ := by
  let hLΩ := hLU.trans hUΩ
  obtain ⟨r,C₀,hC₀,hT⟩ :=
    exists_compact_distribution_pointwise_jet_bound Ω T L hLΩ
  obtain ⟨C₁,hC₁,hE⟩ := exists_matrixSource_cutoffError_jet_bound
    Ω hn hΩb A hA a ha hArep K U hU hUΩ hKU hpos
    (L : Set E) L.isCompact hLU χ hχ r
  refine ⟨C₀*C₁,mul_nonneg hC₀ hC₁,?_⟩
  intro F b hb hrep
  let ψ := annularMatrixErrorTest L a ha χ hχ W hW hχW hAnnulus b hb
  have he : TestFunction.ofSupportedIn hLΩ ψ =
      matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb := by
    ext x
    rfl
  rw [← he]
  have hj : ∀ i ≤ r, ∀ x ∈ (L : Set E),
      ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ C₁*‖F‖ := by
    intro i hi x hx
    change ‖iteratedFDeriv ℝ i (matrixCutoffError a χ b) x‖ ≤ C₁*‖F‖
    exact hE F b hb hrep i hi x hx
  simpa only [mul_assoc] using hT ψ (C₁*‖F‖)
    (mul_nonneg hC₁ (norm_nonneg F)) hj


end WeightedCalderon.DistributionRegularity
end
