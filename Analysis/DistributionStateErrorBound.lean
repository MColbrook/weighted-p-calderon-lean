module

public import MatrixStateJetBounds
public import DistributionCutoffErrorBound

/-! A true distribution's actual annular cutoff error is controlled by the
ORIGINAL H1 norm of any true homogeneous local weak state, rather than a
forcing derivative norm. Its finite order and all compact jets are derived.
This is the essential estimate for the actual derivative-load source route.
AI-author Codex AI; prior actual elliptic, compact-test,
Hahn-Banach and finite-jet foundations retain their upstream attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_distribution_homogeneousState_cutoffError_bound
    (Ω : Opens E) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E))
    (W : Set E) (hW : IsOpen W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E)) (T : 𝓓'(Ω,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : WkpSpaceOn n 1 2 (Ω : Set E)) (b : E → ℝ) (hb : ContDiff ℝ ∞ b),
        b =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) →
        IsInteriorWeakDivergenceSolution A 0 (restrictCLM hU.measurableSet hUΩ u) →
        ‖T (matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb)‖ ≤ C*‖u‖ := by
  let hLΩ := hLU.trans hUΩ
  obtain ⟨r,C₀,hC₀,hT⟩ :=
    exists_compact_distribution_pointwise_jet_bound Ω T L hLΩ
  obtain ⟨C₁,hC₁,hE⟩ := exists_matrix_restrictedState_cutoffError_bound
    Ω hn U hU hUΩ A a ha hArep hpos (L : Set E) L.isCompact hLU χ hχ r
  refine ⟨C₀*C₁,mul_nonneg hC₀ hC₁,?_⟩
  intro u b hb hrep hweak
  let ψ := annularMatrixErrorTest L a ha χ hχ W hW hχW hAnnulus b hb
  have he : TestFunction.ofSupportedIn hLΩ ψ =
      matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb := by
    ext x
    rfl
  rw [← he]
  have hj : ∀ i ≤ r, ∀ x ∈ (L : Set E),
      ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ C₁*‖u‖ := by
    intro i hi x hx
    change ‖iteratedFDeriv ℝ i (matrixCutoffError a χ b) x‖ ≤ C₁*‖u‖
    exact hE u b hb hrep hweak i hi x hx
  simpa only [mul_assoc] using hT ψ (C₁*‖u‖)
    (mul_nonneg hC₁ (norm_nonneg u)) hj


end WeightedCalderon.DistributionRegularity
end
