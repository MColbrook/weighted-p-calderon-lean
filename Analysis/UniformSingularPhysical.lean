module

public import UniformLinearFlux
public import UniformSingularClosure
public import AERegularBoundary

/-! The singular boundary form specializes to the actual ordinary
uniformly elliptic variational DN map when the background gradient is
bounded above and bounded away from zero throughout the domain. The same
physical real cutoff acts in both boundary slots; a cutoff equal to one on
the boundary disappears altogether. The global bounds remain explicit.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (halo : ∀ᵐ x ∂domainMeasure D.carrier, δ ≤ ‖a x‖)
  (hahi : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
  (χ : Space (m + 1) → ℝ)
  (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)

theorem regularPhysicalTensorLift_eq_uniformTensorLift :
    regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham
        (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi χ hχ hχc =
      (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi).comp
        (physicalCutoffGradientLifting D χ hχ hχc) := by
  apply ContinuousLinearMap.ext
  intro F
  apply Lp.ext
  exact (coeFn_regularPhysicalTensorLift_ae D hp hp2 C δ hC hδ γ a hγm ham
    (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi χ hχ hχc
    (halo.mono (fun _ hx _ => hx)) F).trans
      (coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
        (physicalCutoffGradientLifting D χ hχ hχc F)).symm

theorem regularPhysicalBoundaryForm_eq_uniformLinearDN_localized
    (F H : BoundaryData D 2) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham
        (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi χ hχ hχc F H =
      uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
        (physicalBoundaryCutoff D χ hχ hχc F) (physicalBoundaryCutoff D χ hχ hχc H) := by
  unfold regularPhysicalBoundaryForm
  rw [singular_weightedClosure_eq_H10_range D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi hp2]
  rw [regularPhysicalTensorLift_eq_uniformTensorLift D hp hp2 c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi χ hχ hχc]
  rw [HilbertBoundary.projectedBoundaryForm_conormal]
  symm
  exact coercivePhysicalLinearDN_extension D
    (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi) _ _ _
    (physicalBoundaryCutoff D χ hχ hχc F) (physicalBoundaryCutoff D χ hχ hχc H)
    (physicalCutoffHilbertLifting D χ hχ hχc F) (physicalCutoffHilbertLifting D χ hχ hχc H)
    (by rw [physicalBoundaryCutoff_value, physicalCutoffHilbertLifting_trace])
    (by rw [physicalBoundaryCutoff_value, physicalCutoffHilbertLifting_trace])

theorem regularPhysicalBoundaryForm_eq_uniformLinearDN
    (hId : physicalBoundaryCutoff D χ hχ hχc = ContinuousLinearMap.id ℝ (BoundaryData D 2)) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham
        (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi χ hχ hχc =
      uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi := by
  apply ContinuousLinearMap.ext
  intro F
  apply ContinuousLinearMap.ext
  intro H
  rw [regularPhysicalBoundaryForm_eq_uniformLinearDN_localized D hp hp2 c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi χ hχ hχc,
    hId]
  rfl

end WeightedCalderon.WeakProblem

end
