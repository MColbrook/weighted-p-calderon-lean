module

public import BoundaryJoinedReadingCoherence
public import BoundarySourceNonnegative
public import ContinuousTestSeparation
public import SmoothTestPositivity
public import SuperquadraticSmoothRepresentation

/-! Actual nonnegativity of the genuine p>2 weighted inverse kernel.
Nonnegative compact sources have proved nonnegative actual readings; the
actual off-support representation therefore gives nonnegative test pairings
for each smooth off-pole row. A genuine local bump detects any negative
value. Zero outside the actual off-diagonal region handles the rest.
No maximum-principle or positivity certificate is supplied. New proof:
Codex AI; actual source positivity is separately due
to Codex AI. Includes dimension two. -/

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

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "reading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "smooth" => actualCompactBoundaryReading_smooth D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "reciprocity" => actualCompactBoundaryReading_integral_reciprocity D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR


 theorem actualSuperquadraticGreenKernel_nonnegative (q x : Space (m+1)) :
    0 ≤ globalGreen (q,x) := by
  by_cases hqx : (q,x) ∈ regularOffDiagonal Rstar
  · have hq : q ∈ Rstar := hqx.1
    let U : Set (Space (m+1)) := Rstar \ {q}
    have hReg : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
    have hU : IsOpen U := hReg.sdiff isClosed_singleton
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => globalGreen (q,y)) U := by
      apply (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
      intro y hy
      refine ⟨hq,hy.1,?_⟩
      change q ≠ y
      intro he
      exact hy.2 (mem_singleton_iff.mpr he.symm)
    have hpTest (φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space (m+1))))
        (hφ : ∀ y ∈ U, 0 ≤ φ y) :
        0 ≤ ∫ y, globalGreen (q,y) * φ y ∂domainMeasure D.carrier := by
      let ψ : SmoothTest Ropen :=
        ⟨(φ : Space (m+1) → ℝ),φ.contDiff,φ.hasCompactSupport,
          φ.tsupport_subset.trans inter_subset_left⟩
      have hqψ : q ∉ tsupport (ψ : Space (m+1) → ℝ) :=
        fun ht => (φ.tsupport_subset ht).2 (mem_singleton q)
      have hψnonneg : ∀ y ∈ Rstar, 0 ≤ ψ y := by
        intro y hy
        by_cases hyU : y ∈ U
        · exact hφ y hyU
        · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport
            (fun ht => hyU (φ.tsupport_subset ht))
          change 0 ≤ φ y
          rw [hz]
      have hrep := actualSuperquadraticGreenKernel_smooth_reading_off_support
        D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
        hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset ψ subset_rfl
        (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset subset_rfl
        q hq hqψ
      change 0 ≤ ∫ y, globalGreen (q,y) * ψ y ∂domainMeasure D.carrier
      rw [hrep.2]
      exact actualBoundarySmoothReading_nonnegative D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset ψ subset_rfl
        hψnonneg q hq
    exact smooth_nonnegative_of_nonnegative_compact_test_pairings D.carrier U hU
      (inter_subset_left.trans hRΩ) (fun y => globalGreen (q,y)) hs hpTest x
      ⟨hqx.2.1,fun he => hqx.2.2 (mem_singleton_iff.mp he).symm⟩
  · rw [actualSuperquadraticGreenKernel_zero_outside D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR (q,x) hqx]

end WeightedCalderon.SuperquadraticSource
end
