module

public import SuperquadraticPhysicalBoundary
public import AERegularBoundary

/-! Explicit bounds for the actual physical boundary operators. Hilbert
orthogonal residual projection is a contraction. The actual tensor
multiplier norm is bounded by the square root of the proved coefficient
bound. Thus all constants in the physical boundary form estimate are
literal derived quantities, rather than unspecified boundedness fields. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.HilbertBoundary

open scoped InnerProductSpace

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem residualProjection_norm_apply_le (M : ClosedSubmodule ℝ H) (x : H) :
    ‖HilbertAffine.residualProjection M x‖ ≤ ‖x‖ :=
  (HilbertAffine.residualProjection_minimal M x x (by simp only [sub_self, zero_mem])).1

theorem projectedBoundaryForm_norm_le (M : ClosedSubmodule ℝ H) (L : B →L[ℝ] H) :
    ‖projectedBoundaryForm M L‖ ≤ ‖L‖ ^ 2 := by
  have hnorm : ‖(HilbertAffine.residualProjection M).comp L‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro x
    exact (residualProjection_norm_apply_le M (L x)).trans (L.le_opNorm x)
  exact (boundaryForm_norm_le _).trans (by
    simpa only [← pow_two] using mul_self_le_mul_self (norm_nonneg _) hnorm)

end WeightedCalderon.HilbertBoundary

namespace WeightedCalderon

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cutoffTensorSqrtLpTwo_norm_le (p K : ℝ) (hp : 1 < p) (hK : 0 ≤ K)
    (κ γ : X → ℝ) (a : X → E)
    (hκm : AEStronglyMeasurable κ μ) (hγm : AEStronglyMeasurable γ μ)
    (ham : AEStronglyMeasurable a μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hcoef : ∀ᵐ x ∂μ, κ x ^ 2 * (γ x * ‖a x‖ ^ (p - 2) * max 1 (p - 1)) ≤ K) :
    ‖cutoffTensorSqrtLpTwo p K hp hK κ γ a hκm hγm ham hγnonneg hcoef‖ ≤ Real.sqrt K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro b
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hK]
  unfold cutoffTensorSqrtLpTwo
  simp only [LinearMap.mkContinuous_apply]
  exact cutoffTensorSqrtLpTwoLinear_norm_sq_le p K hp κ γ a hκm hγm ham hγnonneg hcoef b

end WeightedCalderon

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter
open scoped ENNReal Sobolev InnerProductSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
theorem regularPhysicalBoundaryForm_bound
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F H : BoundaryData D 2) :
    ‖regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F H‖ ≤
      (C * δ ^ (p - 2) * max 1 (p - 1)) * ‖physicalCutoffGradientLifting D χ hχ hχc‖ ^ 2 * ‖F‖ * ‖H‖ := by
  let K := C * δ ^ (p - 2) * max 1 (p - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let T := singularRegularTensorSqrtLpTwo p C 1 δ hp hp2 hC (by norm_num) hδ
    (regularIndicator δ a) γ a (regularIndicator_aestronglyMeasurable D.carrier δ a ham)
    hγm ham hγnonneg hγhi (Eventually.of_forall (regularIndicator_abs_le_one δ a))
      (Eventually.of_forall (regularIndicator_window δ a))
  have hT : ‖T‖ ≤ Real.sqrt K := by
    have hgen : ‖T‖ ≤ Real.sqrt ((1 : ℝ) ^ 2 * K) := by
      unfold T singularRegularTensorSqrtLpTwo
      exact cutoffTensorSqrtLpTwo_norm_le p ((1 : ℝ) ^ 2 * K) hp (by positivity)
        (regularIndicator δ a) γ a (regularIndicator_aestronglyMeasurable D.carrier δ a ham)
        hγm ham hγnonneg (by
          filter_upwards [hγnonneg, hγhi] with x hγx hγCx
          exact singular_regular_window_coefficient_le p C 1 δ (regularIndicator δ a x) (γ x)
            hp2 hC (by norm_num) hδ (a x) hγx hγCx (regularIndicator_abs_le_one δ a x)
              (regularIndicator_window δ a x))
    simpa only [one_pow, one_mul] using hgen
  have hL : ‖regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc‖ ≤
      Real.sqrt K * ‖physicalCutoffGradientLifting D χ hχ hχc‖ :=
    (ContinuousLinearMap.opNorm_comp_le T (physicalCutoffGradientLifting D χ hχ hχc)).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  let L := regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc
  let M := SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
  have hRF : ‖HilbertAffine.residualProjection M (L F)‖ ≤
      (Real.sqrt K * ‖physicalCutoffGradientLifting D χ hχ hχc‖) * ‖F‖ :=
    (HilbertBoundary.residualProjection_norm_apply_le M (L F)).trans
      ((L.le_opNorm F).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg F)))
  have hRH : ‖HilbertAffine.residualProjection M (L H)‖ ≤
      (Real.sqrt K * ‖physicalCutoffGradientLifting D χ hχ hχc‖) * ‖H‖ :=
    (HilbertBoundary.residualProjection_norm_apply_le M (L H)).trans
      ((L.le_opNorm H).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg H)))
  change ‖⟪HilbertAffine.residualProjection M (L F), HilbertAffine.residualProjection M (L H)⟫_ℝ‖ ≤ _
  calc
    _ ≤ ‖HilbertAffine.residualProjection M (L F)‖ * ‖HilbertAffine.residualProjection M (L H)‖ := norm_inner_le_norm _ _
    _ ≤ ((Real.sqrt K * ‖physicalCutoffGradientLifting D χ hχ hχc‖) * ‖F‖) *
        ((Real.sqrt K * ‖physicalCutoffGradientLifting D χ hχ hχc‖) * ‖H‖) :=
      mul_le_mul hRF hRH (norm_nonneg _) (by positivity)
    _ = (Real.sqrt K) ^ 2 * ‖physicalCutoffGradientLifting D χ hχ hχc‖ ^ 2 * ‖F‖ * ‖H‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hK]
end WeightedCalderon.WeakProblem

end
