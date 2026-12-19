module

public import BoundaryJoinedKernel

/-! A named actual global superquadratic inverse kernel on the full union
of regular components joined to the noncritical physical boundary patch.
The anchored reading cover is constructed from the existing genuine
weighted source inverse; no kernel/cover certificate is an input.
This leaf adds total symmetry, diagonal value and global measurability to
the already proved actual jointly smooth off-diagonal construction.
The diagonal source laws and comparison are subsequent steps.
New assembly: Codex AI. Dimension two is retained. -/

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

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne hγR haR
 theorem actualSuperquadraticGreenCover (q : Space (m+1) × Space (m+1))
    (hq : q ∈ regularOffDiagonal Rstar) : ∃ r : Rect, q.1 ∈ r.V ∧ q.2 ∈ r.U :=
  exists_kernel_rectangle_at D C hp hC γ a hγm hγnonneg hγC ha c N hc hN ham
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q.1 q.2 hq.1 hq.2.1 hq.2.2

local notation "cover" => actualSuperquadraticGreenCover D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 def actualSuperquadraticGreenKernel : Space (m+1) × Space (m+1) → ℝ :=
  patchedKernel D C hp hC γ a hγm hγnonneg hγC ha Rstar cover

local notation "Kern" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenKernel_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Kern (regularOffDiagonal Rstar) :=
  patchedKernel_contDiffOn D C hp hC γ a hγm hγnonneg hγC ha Rstar cover

 theorem actualSuperquadraticGreenKernel_zero_outside (q : Space (m+1) × Space (m+1))
    (hq : q ∉ regularOffDiagonal Rstar) : Kern q = 0 := by
  unfold actualSuperquadraticGreenKernel patchedKernel
  rw [dif_neg hq]

 theorem actualSuperquadraticGreenKernel_diagonal (x : Space (m+1)) : Kern (x,x) = 0 :=
  actualSuperquadraticGreenKernel_zero_outside D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR (x,x) (by simp [regularOffDiagonal])

 theorem actualSuperquadraticGreenKernel_symmetric (x y : Space (m+1)) : Kern (x,y) = Kern (y,x) := by
  by_cases hq : (x,y) ∈ regularOffDiagonal Rstar
  · exact patchedKernel_symmetric D C hp hC γ a hγm hγnonneg hγC ha Rstar cover x y hq.1 hq.2.1 hq.2.2
  · have hs : (y,x) ∉ regularOffDiagonal Rstar := fun h => hq ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [actualSuperquadraticGreenKernel_zero_outside D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR (x,y) hq,
      actualSuperquadraticGreenKernel_zero_outside D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR (y,x) hs]

 theorem actualSuperquadraticGreenKernel_measurable : Measurable Kern := by
  classical
  have hO := regularOffDiagonal_isOpen Rstar (boundaryJoinedRegular_isOpen D a haCont Γ)
  have heq : (regularOffDiagonal Rstar).piecewise Kern (fun _ => 0) = Kern := by
    funext q
    by_cases hq : q ∈ regularOffDiagonal Rstar
    · simp only [piecewise_eq_of_mem _ _ _ hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq,
        actualSuperquadraticGreenKernel_zero_outside D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
          hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq]
  rw [← heq]
  exact (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).continuousOn.measurable_piecewise continuousOn_const hO.measurableSet

end WeightedCalderon.SuperquadraticSource
end
