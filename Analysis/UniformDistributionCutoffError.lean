module

public import DistributionCutoffErrorBound
public import DistributionStateErrorBound

/-! Explicit UNIFORM dependence of actual cutoff-error estimates on the native
finite-order distribution bound. Geometry and derivative order fix C BEFORE all
native distributions and their order-bound constants. Actual source/state jets
prove the estimate; no source-to-jet estimate or regularity certificate is added.
Codex AI; this factors the actual already attributed
DistributionCutoffErrorBound/DistributionStateErrorBound kernel proofs. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeFiniteOrderBound (Ω : Opens E) (L : Compacts E)
    (hLΩ : (L : Set E) ⊆ (Ω : Set E)) (r : ℕ) (T : 𝓓'(Ω,ℝ)) (M : ℝ) : Prop :=
  ∀ (ψ : 𝓓_{L}(E,ℝ)) (B : ℝ), 0 ≤ B →
    (∀ i ≤ r, ∀ x ∈ (L : Set E), ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ B) →
      ‖T (TestFunction.ofSupportedIn hLΩ ψ)‖ ≤ M*B

 theorem exists_matrixSource_cutoffError_uniform_finite_order_bound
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
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
        nativeFiniteOrderBound Ω L (hLU.trans hUΩ) r T M →
      ∀ (F : SourceBanach.supportedL2Subspace
          (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E))
        (b : E → ℝ) (hb : ContDiff ℝ ∞ b),
        b =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) →
        ‖T (matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb)‖ ≤ (M*C)*‖F‖ := by
  let hLΩ := hLU.trans hUΩ
  obtain ⟨C₁,hC₁,hE⟩ := exists_matrixSource_cutoffError_jet_bound
    Ω hn hΩb A hA a ha hArep K U hU hUΩ hKU hpos
    (L : Set E) L.isCompact hLU χ hχ r
  refine ⟨C₁,hC₁,?_⟩
  intro T M hM hT F b hb hrep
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


 theorem exists_homogeneousState_cutoffError_uniform_finite_order_bound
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
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
        nativeFiniteOrderBound Ω L (hLU.trans hUΩ) r T M →
      ∀ (u : WkpSpaceOn n 1 2 (Ω : Set E)) (b : E → ℝ) (hb : ContDiff ℝ ∞ b),
        b =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) →
        IsInteriorWeakDivergenceSolution A 0 (restrictCLM hU.measurableSet hUΩ u) →
        ‖T (matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb)‖ ≤ (M*C)*‖u‖ := by
  let hLΩ := hLU.trans hUΩ
  obtain ⟨C₁,hC₁,hE⟩ := exists_matrix_restrictedState_cutoffError_bound
    Ω hn U hU hUΩ A a ha hArep hpos (L : Set E) L.isCompact hLU χ hχ r
  refine ⟨C₁,hC₁,?_⟩
  intro T M hM hT u b hb hrep hweak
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
