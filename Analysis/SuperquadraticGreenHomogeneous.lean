module

public import SuperquadraticGreenCandidate

/-! Both literal homogeneous variable equations of the named actual
superquadratic kernel away from its pole. These are instantiated from the
proved true weighted inverse rectangles and their actual germ gluing.
No point-source or off-diagonal PDE certificate is an input.
New assembly: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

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

local notation "cover" => actualSuperquadraticGreenCover D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "Kern" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenKernel_column_PDE
    (x y : Space (m+1)) (hx : x ∈ Rstar) (hy : y ∈ Rstar) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => Kern (x,w)) z) i) y) = 0 :=
  patchedKernel_column_PDE D C hp hC γ a hγm hγnonneg hγC ha Rstar cover x y hx hy hne

 theorem actualSuperquadraticGreenKernel_row_PDE
    (x y : Space (m+1)) (hx : x ∈ Rstar) (hy : y ∈ Rstar) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => Kern (w,y)) z) i) x) = 0 :=
  patchedKernel_row_PDE D C hp hC γ a hγm hγnonneg hγC ha Rstar cover x y hx hy hne

end WeightedCalderon.SuperquadraticSource
end
