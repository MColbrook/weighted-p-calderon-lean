module

public import SuperquadraticGreenDiagonalComparison
public import WindowParametrixGeometry
public import OffDiagonalSmoothExtension

/-! Whole prescribed-window smooth comparison in the superquadratic
branch. Every local diagonal cutoff is chosen in the SAME prescribed
Dirichlet domain, then true off-diagonal smooth extension glues the
constructed germs on its full product. The common physical background
bounds remain explicit; the local positive lower gradient band is derived
for every window with closure in the boundary-joined regular union.
No cutoff, Green matching or smooth-extension witness is assumed.
New proof: Codex AI. Includes dimension two. -/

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

section FixedWindow
variable (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ)
    (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖)
local notation "hWΩ" => hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hp1" => (lt_trans (show (1 : ℝ) < 2 from one_lt_two) hp)
local notation "hγW" => hγR.mono hWR
local notation "haW" => haR.mono hWR
local notation "hloW" => (fun x hx => hγlo x (hWΩ hx))
local notation "hhiW" => (fun x hx => hγhi x (hWΩ hx))
local notation "hahiW" => (fun x hx => hahi x (hWΩ hx))
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW

 theorem actualSuperquadraticGreenKernel_comparison_on_full_window :
    ∃ H : Space (m+1) × Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) - localGreen (x,y) = H (x,y) := by
  have hglob : ContDiffOn ℝ (⊤ : ℕ∞) globalGreen
      (regularOffDiagonal (W : Set (Space (m+1)))) :=
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).mono
      (fun z hz => ⟨hWR hz.1,hWR hz.2.1,hz.2.2⟩)
  have hlocal := uniformGreenKernel_smooth W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW
  apply exists_global_smooth_extension_off_diagonal (W : Set (Space (m+1))) W.isOpen
    (fun z => globalGreen z - localGreen z) (hglob.sub hlocal)
  intro q hq
  obtain ⟨χ,B,U,Q,hB,hU,hQ,hqQ,hχone,hQB,hQW,hUW,hUQ,htrans,hQc,hQclosBW⟩ :=
    exists_parametrix_geometry_in_window W q hq
  obtain ⟨H,hH,hEq⟩ := actualSuperquadraticGreenKernel_difference_has_smooth_extension D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB
  exact ⟨Q,hQ,hqQ,hQW,H,hH,hEq⟩

end FixedWindow

 theorem actualSuperquadraticGreenKernel_comparison_on_every_regular_window
    (W : TopologicalSpace.Opens (Space (m+1)))
    (hWclos : closure (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ) :
    ∃ (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖),
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) -
          uniformGreenKernel (m := m) W
            (D.bounded.subset ((subset_closure.trans hWclos).trans
              ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)))
            p c C δW N (lt_trans one_lt_two hp) hc hC hδW hN γ a
            (hγR.mono (subset_closure.trans hWclos)) (haR.mono (subset_closure.trans hWclos))
            (fun x hx => hγlo x (((subset_closure.trans hWclos).trans
              ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
            (fun x hx => hγhi x (((subset_closure.trans hWclos).trans
              ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx)) haloW
            (fun x hx => hahi x (((subset_closure.trans hWclos).trans
              ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx)) (x,y) = H (x,y) := by
  have hWR : (W : Set (Space (m+1))) ⊆ Rstar := subset_closure.trans hWclos
  have hWΩ : (W : Set (Space (m+1))) ⊆ (D.carrier : Set (Space (m+1))) :=
    hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  have hWb : Bornology.IsBounded (W : Set (Space (m+1))) := D.bounded.subset hWΩ
  obtain ⟨δ,hδ,hband⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, δ ≤ ‖a x‖ := by
    by_cases hne : (W : Set (Space (m+1))).Nonempty
    · obtain ⟨z,hz,hmin⟩ := hWb.isCompact_closure.exists_isMinOn (hne.mono subset_closure)
        (haR.continuousOn.mono hWclos).norm
      exact ⟨‖a z‖,norm_pos_iff.mpr ((boundaryJoinedRegular_subset_regular D.carrier a Γ) (hWclos hz)).2,
        fun x hx => hmin (subset_closure hx)⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  obtain ⟨H,hH,hEq⟩ := actualSuperquadraticGreenKernel_comparison_on_full_window D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR W hWR δ hδ hband
  exact ⟨δ,hδ,hband,H,hH,hEq⟩

end WeightedCalderon.SuperquadraticSource
end
