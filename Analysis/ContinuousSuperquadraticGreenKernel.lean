module

public import ContinuousBoundaryJoinedDataReadings
public import SuperquadraticGreenDistribution
public import SuperquadraticGreenPointSource
public import SuperquadraticGreenNonnegative

/-! Raw original-weight specialization of the actual p>2 weighted Green
kernel and its native distribution. The SAME numerical selector used by
the actual continuous-background source operator/readings supplies every
bound and measurability/Lp fact before the boundary patch, support and
source. No numerical cap, desired inverse, Green certificate or native
regularity witness is supplied. The fixed field's actual continuity on
closure and smoothness on the actual regular union remain explicit;
arbitrary critical-background regularity is a separate theorem.
Codex AI; reuses the actual numerical selector and
source readings by Codex AI. Includes dimension two. -/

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

 def continuousSuperquadraticGreenKernel : Space (m+1) × Space (m+1) → ℝ :=
  actualSuperquadraticGreenKernel D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

local notation "Kern" => continuousSuperquadraticGreenKernel D hp γ a hγ haCont Γ hΓ hΓne haR

 def continuousSuperquadraticGreenDistribution :
    Distribution (kernelProductDomain Rstar hR) ℝ ⊤ :=
  actualSuperquadraticGreenDistribution D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

 theorem continuousSuperquadraticGreenKernel_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) Kern (regularOffDiagonal Rstar) :=
  actualSuperquadraticGreenKernel_smooth D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

 theorem continuousSuperquadraticGreenKernel_symmetric (x y : Space (m+1)) :
    Kern (x,y) = Kern (y,x) :=
  actualSuperquadraticGreenKernel_symmetric D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR x y

 theorem continuousSuperquadraticGreenKernel_nonnegative (x y : Space (m+1)) :
    0 ≤ Kern (x,y) :=
  actualSuperquadraticGreenKernel_nonnegative D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR x y

 theorem continuousSuperquadraticGreenKernel_measurable : Measurable Kern :=
  actualSuperquadraticGreenKernel_measurable D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

 theorem continuousSuperquadraticGreenKernel_locallyIntegrable_joint :
    LocallyIntegrableOn Kern (Rstar ×ˢ Rstar) :=
  actualSuperquadraticGreenKernel_locallyIntegrable_joint D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

 theorem continuousSuperquadraticGreenKernel_point_source_rows
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : TestFunctionOn (m+1) Rstar) :
    Integrable (fun x => Kern (q,x) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient φ.1.toFun y) i) x)))
      (domainMeasure D.carrier) ∧
      (∫ x, Kern (q,x) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun y => fluxDerivative p (γ y) (a y) (gradient φ.1.toFun y) i) x))
        ∂domainMeasure D.carrier) = φ.1.toFun q :=
  actualSuperquadraticGreenKernel_point_source_rows D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR q hq φ

 theorem continuousSuperquadraticGreenKernel_point_source_columns
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : TestFunctionOn (m+1) Rstar) :
    Integrable (fun x => Kern (x,q) *
      (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient φ.1.toFun y) i) x)))
      (domainMeasure D.carrier) ∧
      (∫ x, Kern (x,q) *
        (-(∑ i : Fin (m+1), PDE.partialDeriv i
          (fun y => fluxDerivative p (γ y) (a y) (gradient φ.1.toFun y) i) x))
        ∂domainMeasure D.carrier) = φ.1.toFun q :=
  actualSuperquadraticGreenKernel_point_source_columns D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR q hq φ

 theorem continuousSuperquadraticGreenDistribution_apply
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    Integrable (fun z => Kern z * φ z) ∧
      continuousSuperquadraticGreenDistribution D hp γ a hγ haCont Γ hΓ hΓne haR φ =
        ∫ z, Kern z * φ z :=
  actualSuperquadraticGreenDistribution_apply D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR φ

end WeightedCalderon.SuperquadraticSource
end
