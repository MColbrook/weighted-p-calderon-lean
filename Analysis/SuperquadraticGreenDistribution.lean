module

public import SuperquadraticGreenIntegrability
public import GreenKernelDistributions

/-! The genuine product distribution of the actual global superquadratic
weighted inverse kernel. Actual joint Lebesgue local L1 through the
diagonal justifies every compact-test application of the native Mathlib
Distribution.ofFun; the nonintegrable fallback is not used.
Reuse: Mathlib Distribution.ofFun, Anatole Dedecker and Luigi Massacci,
Apache-2.0, and the attributed actual kernel/L1 chain. New assembly:
Codex AI. Dimension two is retained. The embedding
alone does not assert the product differential equations. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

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
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ

 def actualSuperquadraticGreenDistribution : Distribution (kernelProductDomain Rstar hR) ℝ ⊤ :=
  Distribution.ofFun (kernelProductDomain Rstar hR) globalGreen volume ⊤

 theorem actualSuperquadraticGreenDistribution_apply
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    Integrable (fun z => globalGreen z * φ z) ∧
      actualSuperquadraticGreenDistribution D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
        hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ = ∫ z, globalGreen z * φ z := by
  have hloc := actualSuperquadraticGreenKernel_locallyIntegrable_joint D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
  refine ⟨?_,?_⟩
  · simpa only [smul_eq_mul,mul_comm] using φ.integrable_smul hloc
  · change Distribution.ofFun (kernelProductDomain Rstar hR) globalGreen volume ⊤ φ = _
    simpa only [smul_eq_mul,mul_comm] using
      (Distribution.ofFun_apply (Ω := kernelProductDomain Rstar hR) (φ := φ) hloc)

end WeightedCalderon.SuperquadraticSource
end
