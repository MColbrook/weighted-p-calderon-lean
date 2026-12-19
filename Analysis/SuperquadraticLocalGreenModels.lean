module

public import SuperquadraticGreenWindowComparison
public import LocalParametrixGeometry

/-! An actual local Dirichlet model at every point of the complete
boundary-joined regular union, with a jointly smooth difference on the
whole model-domain product. The noncritical ball, positive lower gradient
band and smooth comparison are constructed from the actual background.
No model Green kernel, inverse certificate or diagonal comparison is
supplied. New proof: Codex AI. Dimension two retained. -/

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

 theorem actualSuperquadraticGreenKernel_exists_local_model
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    ∃ (W : TopologicalSpace.Opens (Space (m+1)))
        (hWR : (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ)
        (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖)
        (H : Space (m+1) × Space (m+1) → ℝ),
      q ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) -
        uniformGreenKernel (m := m) W
          (D.bounded.subset (hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)))
          p c C δW N (lt_trans one_lt_two hp) hc hC hδW hN γ a (hγR.mono hWR) (haR.mono hWR)
          (fun x hx => hγlo x ((hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
          (fun x hx => hγhi x ((hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
          haloW (fun x hx => hahi x ((hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
          (x,y) = H (x,y) := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  obtain ⟨δ,W,χ,B,U,Q,hδ,hWb,hWc,hWclosR,hband,hB,hU,hQ,hqQ,hχone,hQB,hQW,hUW,hUQ,htrans,hQc,hQclosBW,hradius⟩ :=
    exists_local_parametrix_geometry Rstar hR a haR.continuousOn
      (fun x hx => ((boundaryJoinedRegular_subset_regular D.carrier a Γ) hx).2) q hq
  have hWR : (W : Set (Space (m+1))) ⊆ Rstar := subset_closure.trans hWclosR
  obtain ⟨H,hH,hEq⟩ := actualSuperquadraticGreenKernel_comparison_on_full_window D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR W hWR δ hδ hband
  exact ⟨W,hWR,δ,hδ,hband,H,hQW hqQ,hH,hEq⟩

end WeightedCalderon.SuperquadraticSource
end
