module

public import RegularBoundaryConormal

/-!
# Physical localized boundary quadratic form equals the actual singular minimum

A genuine H1 boundary lift has an actual Lp weak gradient for p<2 on the
bounded domain. Support of the same compact real cutoff supplies the exact
critical-set constraint and finite literal quadratic energy; no bounded
pointwise gradient premise is imposed on the lift. The physical bounded
symmetric boundary form is identified with the attained singular Sobolev
minimum, using the proved projection/minimum identification.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

/-- The actual Lp version of an actual L2 vector field on the bounded domain. -/
def physicalLpOfL2 (D : SmoothBoundedDomain (m + 1)) (hp2 : p < 2)
    (b : Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier) := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  exact ((Lp.memLp b).mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le)).toLp b

theorem coeFn_physicalLpOfL2 (D : SmoothBoundedDomain (m + 1)) (hp2 : p < 2)
    (b : Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    (physicalLpOfL2 D hp2 b : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier] b := by
  unfold physicalLpOfL2
  exact MemLp.coeFn_toLp _

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (χ : Space (m + 1) → ℝ)
  (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)

/-- Actual Lp gradient of the localized physical half-Sobolev lift. -/
def physicalCutoffGradientLp (F : BoundaryData D 2) :
    Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier) :=
  physicalLpOfL2 D hp2 (physicalCutoffGradientLifting D χ hχ hχc F)

include hp C hC hδ hγm ham hγnonneg hγhi in
theorem zero_admissible_physicalCutoffGradient
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    SingularRecovery.IsAdmissible γ a (physicalCutoffGradientLp D hp2 χ hχ hχc F)
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) := by
  let G := physicalCutoffGradientLp D hp2 χ hχ hχc F
  let T := regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F
  have hG : (G : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (physicalCutoffGradientLifting D χ hχ hχc F : Space (m + 1) → Space (m + 1)) :=
    coeFn_physicalLpOfL2 D hp2 _
  have heq : physicalCutoffHilbertLifting D χ hχ hχc F =
      compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F) :=
    compactCoefficientMultiplier_eq_scalar D χ hχ hχc (physicalHilbertLifting D F)
  have hgradZero : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ tsupport χ →
      physicalCutoffGradientLifting D χ hχ hχc F x = 0 := by
    simpa only [physicalCutoffGradientLifting, ContinuousLinearMap.comp_apply, heq] using
      compactScalarMultiplier_gradient_zero_ae D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F)
  have hcrit : ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → G x = 0 := by
    filter_upwards [hG, hgradZero] with x hGx hzx hax
    rw [hGx]
    apply hzx
    intro hx
    have hb := hwindow x hx
    rw [hax, norm_zero] at hb
    exact (not_le_of_gt hδ) hb
  have hT := coeFn_regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  have hQ : Integrable (fun x => ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ)
      (domainMeasure D.carrier) := by
    apply (L2.integrable_inner (𝕜 := ℝ) T T).congr
    filter_upwards [hG, hT, hγnonneg] with x hGx hTx hγx
    change ⟪T x, T x⟫_ℝ = _
    change G x = wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc F) x at hGx
    rw [hTx, ← hGx]
    exact tensorSqrt_inner p (γ x) hp hγx (a x) (G x) (G x)
  simpa only [SingularRecovery.IsAdmissible, map_zero, add_zero, domainMeasure] using And.intro hcrit hQ

theorem quadraticField_physicalCutoffGradient
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
      (physicalCutoffGradientLp D hp2 χ hχ hχc F)
      (by simpa only [map_zero, add_zero] using
        (zero_admissible_physicalCutoffGradient D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F).2) =
      regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F := by
  apply Lp.ext
  filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
      (physicalCutoffGradientLp D hp2 χ hχ hχc F) _,
    coeFn_physicalLpOfL2 D hp2 (physicalCutoffGradientLifting D χ hχ hχc F),
    coeFn_regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F]
    with x hQx hGx hTx
  exact hQx.trans ((congrArg (fun z => tensorSqrt p (γ x) (a x) z) hGx).trans hTx.symm)

theorem regularPhysicalBoundaryForm_self_eq_minimum
    (c : ℝ) (hc : 0 < c) (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F F =
      SingularRecovery.reducedQuadraticCost γ a (physicalCutoffGradientLp D hp2 χ hχ hχc F) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  have hG := zero_admissible_physicalCutoffGradient D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  have hmin := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc hC D.bounded
    γ a hγm hγlo hγhi ha (physicalCutoffGradientLp D hp2 χ hχ hχc F) hG
  have hfield := quadraticField_physicalCutoffGradient D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  rw [hfield] at hmin
  unfold regularPhysicalBoundaryForm HilbertBoundary.projectedBoundaryForm
  rw [HilbertBoundary.boundaryForm_self]
  exact hmin.symm

end WeightedCalderon.WeakProblem

end
