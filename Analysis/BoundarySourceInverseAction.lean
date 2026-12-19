module

public import BoundaryJoinedCanonical
public import RegularTestSourceSupport
public import BoundaryJoinedTestForcing
public import SourceTestTensorPairing
public import BoundaryJoinedForcingSupport

/-! Genuine compact regular-test inverse action for the SAME constructed
superquadratic source operator T_K. Its forcing is the true global smooth
compact negative DJ divergence, even with arbitrary coefficients outside
the regular union. Actual tensor-root inner products and the proved
ambient compact-test IBP discharge the M equation. Actual source uniqueness
identifies T_K f_phi with the test embedding, and genuine every-readout
compatibility gives pointwise reading equality on the whole regular union.
No global H1 state, common lower gradient band, inverse-action or pole-law
certificate is supplied. Dimensions one/two and multiple components remain.
Author: Codex AI. Reuses LocalTestForcing's attributed
compact-flux IBP, the actual source/density/readout proofs by Codex AI
Codex AI, pinned Mathlib/PDEAtlas Apache-2.0 foundations. -/

set_option autoImplicit false
set_option quotPrecheck false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility WeightedCalderon.GreenSource
open SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ ∞ γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a Γ))

local notation "Form" => (WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha).toSubmodule
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "noncritical" => (fun x hx ↦ (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).2)
local notation "forcing" => boundaryJoinedTestForcing p D γ a haCont Γ hγR haR
local notation "forcingSupport" => boundaryJoinedTestForcing_tsupport_subset p D γ a haCont Γ hγR haR
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "embed" => openTestInclusion D.carrier Ropen hRΩ
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

 theorem actualBoundarySource_test_inverse
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    (T K hK hKR (rsource (forcing φ) : Source) : Form) =
      (e (embed φ : SmoothTest D.carrier) : Form) := by
  let F : Source := rsource (forcing φ)
  let Φ : SmoothTest D.carrier := embed φ
  change T K hK hKR F = e Φ
  have hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0 :=
    boundaryJoinedTestForcing_source_supported p D γ a haCont Γ hγR haR K φ hφK
  have hFAE : (F : Space (m+1) → ℝ) =ᵐ[domainMeasure D.carrier]
      (localDJForcingLp Rstar D.carrier (boundaryJoinedRegular_isOpen D a haCont Γ)
        p γ a hγR haR noncritical (sourceSmoothTestOn Ropen φ) : Space (m+1) → ℝ) :=
    boundaryJoinedTestForcing_ae p D γ a haCont Γ hγR haR φ
  have hΦfun : (Φ : Space (m+1) → ℝ) = (φ : Space (m+1) → ℝ) := rfl
  have hφOnfun : (sourceSmoothTestOn Ropen φ).1.toFun = (φ : Space (m+1) → ℝ) := rfl
  symm
  apply actualBoundarySourceOperator_unique D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK (e Φ)
  intro ψ
  have hψOnfun : (sourceSmoothTestOn D.carrier ψ).1.toFun = (ψ : Space (m+1) → ℝ) := rfl
  have hform := source_test_tensor_pairing D C hp hC γ a hγm hγnonneg hγC ha Φ ψ
  have hIBP := localDJForcing_tested_ambient Rstar D.carrier
    (boundaryJoinedRegular_isOpen D a haCont Γ) hRΩ p γ a hγR haR noncritical
      (sourceSmoothTestOn Ropen φ) (sourceSmoothTestOn D.carrier ψ)
  calc
    ⟪e Φ,e ψ⟫_ℝ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (gradient (Φ : Space (m+1) → ℝ) x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := hform.2
    _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (gradient (φ : Space (m+1) → ℝ) x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by rw [hΦfun]
    _ = ∫ x, ⟪uniformTestFlux p γ a (sourceSmoothTestOn Ropen φ) x,
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [uniformTestFlux,hφOnfun]
    _ = ∫ x, localDJForcingLp Rstar D.carrier (boundaryJoinedRegular_isOpen D a haCont Γ) p γ a hγR haR noncritical
        (sourceSmoothTestOn Ropen φ) x * ψ x ∂domainMeasure D.carrier := by
      simpa only [hψOnfun,WeightedCalderon.WeakProblem.domainMeasure,SobolevSpace.domainMeasure] using hIBP
    _ = ∫ x, F x * ψ x ∂domainMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [hFAE] with x hx
      rw [hx]

end WeightedCalderon.SuperquadraticSource
