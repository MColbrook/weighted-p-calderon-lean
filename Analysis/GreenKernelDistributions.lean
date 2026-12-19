module

public import UniformGreenLocallyIntegrable
public import SingularGreenProductIntegrability
public import Mathlib.Analysis.Distribution.Distribution

/-!
# Genuine joint distributions of the actual DJ inverse kernels

The actual joint local Lebesgue L1 bounds, including the diagonal, give
continuous linear distributions on the true product open domain.
Every displayed compact-test integral is proved integrable; Mathlib's
nonintegrable-function zero fallback is therefore never used.

The uniform local result retains all p>1 and positive dimensions,
including dimension two. The constrained global singular result retains
1<p<2, the actual original smooth bounded domain, smooth positive
weight and continuous fixed background, and any smooth nonzero open
regular region, without a common lower gradient band there.
No smooth diagonal comparison or superquadratic global result follows
from this embedding alone. The product-distribution differential
equations L_x K = L_y K = delta_diagonal are not proved here; the
separately established per-pole point-source laws remain available.

Reuse: Mathlib Distribution.ofFun (Anatole Dedecker and Luigi Massacci,
Apache-2.0), the attributed actual kernel/L1 proofs by Codex AI
Codex AI, and the root local-L1 interface.
New assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def kernelProductDomain {E : Type*} [TopologicalSpace E]
    (R : Set E) (hR : IsOpen R) : TopologicalSpace.Opens (E × E) :=
  ⟨R ×ˢ R,hR.prod hR⟩

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1)))
    (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

local notation "G" => uniformGreenKernel Ω hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi

def uniformGreenDistribution :
    Distribution (kernelProductDomain (Ω : Set (Space (m+1))) Ω.isOpen) ℝ ⊤ :=
  Distribution.ofFun (kernelProductDomain (Ω : Set (Space (m+1))) Ω.isOpen)
    G volume ⊤

theorem uniformGreenDistribution_apply
    (φ : 𝓓(kernelProductDomain (Ω : Set (Space (m+1))) Ω.isOpen, ℝ)) :
    Integrable (fun z => G z * φ z) volume ∧
      uniformGreenDistribution Ω hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi φ = ∫ z, G z * φ z := by
  have hloc := uniformGreenKernel_locallyIntegrable_joint
    Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
  refine ⟨?_,?_⟩
  · simpa only [smul_eq_mul,mul_comm] using φ.integrable_smul hloc
  · change Distribution.ofFun (kernelProductDomain (Ω : Set (Space (m+1))) Ω.isOpen)
      G volume ⊤ φ = _
    simpa only [smul_eq_mul,mul_comm] using
      (Distribution.ofFun_apply (Ω := kernelProductDomain (Ω : Set (Space (m+1))) Ω.isOpen) (φ := φ) hloc)

end WeightedCalderon.GreenSource

namespace WeightedCalderon.SingularSource

open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)

local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR

theorem actualSingularGreenKernel_locallyIntegrable_joint :
    LocallyIntegrableOn Kern (R ×ˢ R) := by
  rw [locallyIntegrableOn_iff (hR.prod hR).isLocallyClosed]
  intro K hKR hK
  exact actualSingularGreenKernel_integrableOn_isCompact
    D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR

def actualSingularGreenDistribution :
    Distribution (kernelProductDomain R hR) ℝ ⊤ :=
  Distribution.ofFun (kernelProductDomain R hR) Kern volume ⊤

theorem actualSingularGreenDistribution_apply
    (φ : 𝓓(kernelProductDomain R hR, ℝ)) :
    Integrable (fun z => Kern z * φ z) volume ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR φ =
        ∫ z, Kern z * φ z := by
  have hloc := actualSingularGreenKernel_locallyIntegrable_joint
    D hp hp2 γ a hγ haCont R hR hRreg haR
  refine ⟨?_,?_⟩
  · simpa only [smul_eq_mul,mul_comm] using φ.integrable_smul hloc
  · change Distribution.ofFun (kernelProductDomain R hR) Kern volume ⊤ φ = _
    simpa only [smul_eq_mul,mul_comm] using
      (Distribution.ofFun_apply (Ω := kernelProductDomain R hR) (φ := φ) hloc)

end WeightedCalderon.SingularSource
