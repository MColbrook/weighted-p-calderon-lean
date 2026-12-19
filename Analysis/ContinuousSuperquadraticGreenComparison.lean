module

public import ContinuousSuperquadraticGreenKernel

/-! Actual raw original-weight full-window Green comparison. For EVERY
prescribed window whose closure lies in the actual boundary-joined regular
union, a lower gradient band and a genuine jointly smooth difference from
the actual unshifted local Dirichlet Green kernel are constructed on the
ENTIRE window product. The common numerical bounds are derived by the
same selector as the actual raw source operator and global kernel.
No window band, diagonal extension or Green certificate is an input.
Codex AI; includes dimension two. -/

@[expose] public section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.Accessibility
open scoped ENNReal ContDiff Distributions

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))

local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "γsmooth" => original_weight_smooth_on_boundaryJoined D γ a hγ Γ


local notation "Kern" => continuousSuperquadraticGreenKernel D hp γ a hγ haCont Γ hΓ hΓne haR

 def continuousLocalDirichletGreenKernel
    (W : TopologicalSpace.Opens (Space (m+1)))
    (hWclos : closure (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ)
    (δ : ℝ) (hδ : 0 < δ) (halo : ∀ x ∈ W, δ ≤ ‖a x‖) :
    Space (m+1) × Space (m+1) → ℝ :=
  uniformGreenKernel (m := m) W
    (D.bounded.subset ((subset_closure.trans hWclos).trans
      ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)))
    p (bounds).lower (bounds).upper δ (bounds).radius (lt_trans one_lt_two hp)
    (bounds).lower_pos (bounds).upper_nonneg hδ (bounds).radius_pos γ a
    ((γsmooth).mono (subset_closure.trans hWclos)) (haR.mono (subset_closure.trans hWclos))
    (fun x hx => (bounds).weight_lower_point x (((subset_closure.trans hWclos).trans
      ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
    (fun x hx => (bounds).weight_upper_point x (((subset_closure.trans hWclos).trans
      ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))
    halo
    (fun x hx => (bounds).field_upper_point x (((subset_closure.trans hWclos).trans
      ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)) hx))

 theorem continuousSuperquadraticGreenKernel_comparison_on_every_regular_window
    (W : TopologicalSpace.Opens (Space (m+1)))
    (hWclos : closure (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ) :
    ∃ (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖),
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
          Kern (x,y) -
            continuousLocalDirichletGreenKernel D hp γ a hγ haCont Γ haR W hWclos
              δW hδW haloW (x,y) = H (x,y) :=
  actualSuperquadraticGreenKernel_comparison_on_every_regular_window
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR W hWclos

 theorem continuousSuperquadraticGreenKernel_locallyIntegrable_rows
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    LocallyIntegrableOn (fun y => Kern (q,y)) Rstar :=
  actualSuperquadraticGreenKernel_locallyIntegrable_rows
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR q hq

 theorem continuousSuperquadraticGreenKernel_locallyIntegrable_columns
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    LocallyIntegrableOn (fun x => Kern (x,q)) Rstar :=
  actualSuperquadraticGreenKernel_locallyIntegrable_columns
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR q hq

end WeightedCalderon.SuperquadraticSource
end
