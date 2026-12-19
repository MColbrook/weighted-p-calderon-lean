module

public import SuperquadraticLocalPointSource
public import LocalParametrixGeometry

/-! A genuine pole neighborhood for the actual global superquadratic
weighted Green kernel at EVERY point of the whole boundary-joined regular
union. The actual noncritical ball, cutoff geometry and annular argument
construct a local compact-test point law, with all true integrability.
No local point-law or inverse certificate is an input. New proof:
Codex AI. Includes dimension two. -/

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

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

 theorem actualSuperquadraticGreenKernel_exists_pole_neighborhood
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    ∃ Q : Set (Space (m+1)), IsOpen Q ∧ q ∈ Q ∧ Q ⊆ Rstar ∧
      ∀ φ : TestFunctionOn (m+1) Q,
        Integrable (fun x => globalGreen (q,x) *
          (-(∑ i : Fin (m+1), PDE.partialDeriv i
            (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) ∧
        (∫ x, globalGreen (q,x) *
          (-(∑ i : Fin (m+1), PDE.partialDeriv i
            (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) = φ.1.toFun q := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  obtain ⟨δ,W,χ,B,U,Q,hδ,hWb,hWc,hWclosR,hband,hB,hU,hQ,hqQ,hχone,hQB,hQW,hUW,hUQ,htrans,hQc,hQclosBW,hradius⟩ :=
    exists_local_parametrix_geometry Rstar hR a haR.continuousOn
      (fun x hx => ((boundaryJoinedRegular_subset_regular D.carrier a Γ) hx).2) q hq
  have hWR : (W : Set (Space (m+1))) ⊆ Rstar := subset_closure.trans hWclosR
  refine ⟨Q,hQ,hqQ,hQW.trans hWR,?_⟩
  intro φ
  exact actualSuperquadraticGreenKernel_point_source_on_inner_window D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    W hWR δ hδ hband χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB q hqQ φ

end WeightedCalderon.SuperquadraticSource
end
