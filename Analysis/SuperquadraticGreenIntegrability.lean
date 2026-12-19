module

public import SuperquadraticLocalGreenModels
public import GreenDiagonalIntegrability
public import UniformGreenLocallyIntegrable

/-! Genuine Lebesgue local L1 through every pole and the whole diagonal
for the actual global superquadratic weighted inverse kernel. At each
regular pole, a constructed uniform Dirichlet model and a proved smooth
difference transfer actual L1. The complement is already truly smooth.
No global maximum principle, pole L2 assertion or Green regularity
certificate is imposed. New proof: Codex AI.
The model kernels include dimension two and all original components. -/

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

 theorem actualSuperquadraticGreenKernel_locallyIntegrable_rows
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    LocallyIntegrableOn (fun y => globalGreen (q,y)) Rstar := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  obtain ⟨W,hWR,δ,hδ,halo,H,hqW,hH,hEq⟩ :=
    actualSuperquadraticGreenKernel_exists_local_model D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq
  have hWΩ : (W : Set (Space (m+1))) ⊆ (D.carrier : Set (Space (m+1))) :=
    hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  let L := uniformGreenKernel (m := m) W (D.bounded.subset hWΩ) p c C δ N
    (lt_trans one_lt_two hp) hc hC hδ hN γ a (hγR.mono hWR) (haR.mono hWR)
    (fun x hx => hγlo x (hWΩ hx)) (fun x hx => hγhi x (hWΩ hx)) halo (fun x hx => hahi x (hWΩ hx))
  have hmodel := uniformGreenKernel_locallyIntegrable_rows W (D.bounded.subset hWΩ) p c C δ N
    (lt_trans one_lt_two hp) hc hC hδ hN γ a (hγR.mono hWR) (haR.mono hWR)
    (fun x hx => hγlo x (hWΩ hx)) (fun x hx => hγhi x (hWΩ hx)) halo (fun x hx => hahi x (hWΩ hx)) q hqW
  have hGoff : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => globalGreen (q,y)) (Rstar \ {q}) :=
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨hq,hy.1,(by simpa only [mem_singleton_iff] using hy.2 : y ≠ q).symm⟩)
  have hHrow : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H (q,y)) (W : Set (Space (m+1))) :=
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hqW,hy⟩)
  apply function_locallyIntegrable_of_pole_model Rstar hR q hq (fun y => globalGreen (q,y)) hGoff.continuousOn
    W W.isOpen hqW (fun y => L (q,y)) (fun y => H (q,y)) hmodel hHrow.continuousOn
  intro x hx hne
  exact hEq q hqW x hx hne.symm

 theorem actualSuperquadraticGreenKernel_locallyIntegrable_columns
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    LocallyIntegrableOn (fun x => globalGreen (x,q)) Rstar := by
  have heq : (fun x => globalGreen (x,q)) = fun x => globalGreen (q,x) := funext fun x =>
    actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR x q
  rw [heq]
  exact actualSuperquadraticGreenKernel_locallyIntegrable_rows D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq

 theorem actualSuperquadraticGreenKernel_locallyIntegrable_joint :
    LocallyIntegrableOn globalGreen (Rstar ×ˢ Rstar) := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  apply kernel_locallyIntegrable_joint_of_diagonal_models Rstar hR globalGreen
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR)
  intro q hq
  obtain ⟨W,hWR,δ,hδ,halo,H,hqW,hH,hEq⟩ :=
    actualSuperquadraticGreenKernel_exists_local_model D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq
  have hWΩ : (W : Set (Space (m+1))) ⊆ (D.carrier : Set (Space (m+1))) :=
    hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  let L := uniformGreenKernel (m := m) W (D.bounded.subset hWΩ) p c C δ N
    (lt_trans one_lt_two hp) hc hC hδ hN γ a (hγR.mono hWR) (haR.mono hWR)
    (fun x hx => hγlo x (hWΩ hx)) (fun x hx => hγhi x (hWΩ hx)) halo (fun x hx => hahi x (hWΩ hx))
  refine ⟨W,W.isOpen,hqW,hWR,L,H,?_,hH.continuousOn,hEq⟩
  exact uniformGreenKernel_locallyIntegrable_joint W (D.bounded.subset hWΩ) p c C δ N
    (lt_trans one_lt_two hp) hc hC hδ hN γ a (hγR.mono hWR) (haR.mono hWR)
    (fun x hx => hγlo x (hWΩ hx)) (fun x hx => hγhi x (hWΩ hx)) halo (fun x hx => hahi x (hWΩ hx))

end WeightedCalderon.SuperquadraticSource
end
