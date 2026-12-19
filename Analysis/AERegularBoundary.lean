module

public import PhysicalQuadraticMinimum

/-!
# Physical regular-window statements with only intrinsic a.e. hypotheses

All support-window conditions here are imposed only almost everywhere for
the actual restricted domain measure. No condition is imposed on the
arbitrary background gradient representative outside the domain. The
operator definitions are the same genuine physical bounded symmetric maps
as before; actual localized gradients remove the literal auxiliary regular
indicator by the proved support theorem.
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

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (χ : Space (m + 1) → ℝ)
  (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)

theorem coeFn_regularPhysicalTensorLift_ae
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F :
      Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (fun x => tensorSqrt p (γ x) (a x)
        (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc F) x)) := by
  have hT : (regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F :
      Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (fun x => regularIndicator δ a x • tensorSqrt p (γ x) (a x)
        (physicalCutoffGradientLifting D χ hχ hχc F x)) := by
    unfold regularPhysicalTensorLift singularRegularTensorSqrtLpTwo cutoffTensorSqrtLpTwo
    exact coeFn_cutoffTensorSqrtLpTwoLinear p ((1 : ℝ) ^ 2 * (C * δ ^ (p - 2) * max 1 (p - 1))) hp
      (regularIndicator δ a) γ a (regularIndicator_aestronglyMeasurable D.carrier δ a ham)
      hγm ham hγnonneg (by
        filter_upwards [hγnonneg, hγhi] with x hγx hγCx
        exact singular_regular_window_coefficient_le p C 1 δ (regularIndicator δ a x) (γ x)
          hp2 hC (by norm_num) hδ (a x) hγx hγCx (regularIndicator_abs_le_one δ a x)
          (regularIndicator_window δ a x)) (physicalCutoffGradientLifting D χ hχ hχc F)
  have heq : physicalCutoffHilbertLifting D χ hχ hχc F =
      compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F) :=
    compactCoefficientMultiplier_eq_scalar D χ hχ hχc (physicalHilbertLifting D F)
  have hcut : (fun x => regularIndicator δ a x • tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F)) x))
      =ᵐ[domainMeasure D.carrier]
      (fun x => tensorSqrt p (γ x) (a x)
        (wkpGradientCLM (compactScalarSobolevMultiplier D.carrier (2 : ENNReal) χ hχ hχc (physicalHilbertLifting D F)) x)) := by
    filter_upwards [compactScalarMultiplier_gradient_zero_ae D.carrier (2 : ENNReal) χ hχ hχc
      (physicalHilbertLifting D F), hwindow] with x hz hwinx
    by_cases hx : x ∈ tsupport χ
    · have hκ : regularIndicator δ a x = 1 := by
        unfold regularIndicator
        exact indicator_of_mem (show x ∈ {y | δ ≤ ‖a y‖} from hwinx hx) _
      rw [hκ, one_smul]
    · rw [hz hx, map_zero, smul_zero]
  change _ =ᵐ[domainMeasure D.carrier] (fun x => tensorSqrt p (γ x) (a x)
    (physicalCutoffGradientLifting D χ hχ hχc F x))
  apply hT.trans
  simpa only [physicalCutoffGradientLifting, ContinuousLinearMap.comp_apply, heq] using hcut

include hp C hC hδ hγm ham hγnonneg hγhi in
theorem zero_admissible_physicalCutoffGradient_ae
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) (F : BoundaryData D 2) :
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
    filter_upwards [hG, hgradZero, hwindow] with x hGx hzx hwinx hax
    rw [hGx]
    apply hzx
    intro hx
    have hb := hwinx hx
    rw [hax, norm_zero] at hb
    exact (not_le_of_gt hδ) hb
  have hT := coeFn_regularPhysicalTensorLift_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  have hQ : Integrable (fun x => ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ)
      (domainMeasure D.carrier) := by
    apply (L2.integrable_inner (𝕜 := ℝ) T T).congr
    filter_upwards [hG, hT, hγnonneg] with x hGx hTx hγx
    change ⟪T x, T x⟫_ℝ = _
    change G x = wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc F) x at hGx
    rw [hTx, ← hGx]
    exact tensorSqrt_inner p (γ x) hp hγx (a x) (G x) (G x)
  simpa only [SingularRecovery.IsAdmissible, map_zero, add_zero, domainMeasure] using And.intro hcrit hQ

theorem quadraticField_physicalCutoffGradient_ae
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
      (physicalCutoffGradientLp D hp2 χ hχ hχc F)
      (by simpa only [map_zero, add_zero] using
        (zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F).2) =
      regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F := by
  apply Lp.ext
  filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
      (physicalCutoffGradientLp D hp2 χ hχ hχc F) _,
    coeFn_physicalLpOfL2 D hp2 (physicalCutoffGradientLifting D χ hχ hχc F),
    coeFn_regularPhysicalTensorLift_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F]
    with x hQx hGx hTx
  exact hQx.trans ((congrArg (fun z => tensorSqrt p (γ x) (a x) z) hGx).trans hTx.symm)

theorem regularPhysicalBoundaryForm_self_eq_minimum_ae
    (c : ℝ) (hc : 0 < c) (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc F F =
      SingularRecovery.reducedQuadraticCost γ a (physicalCutoffGradientLp D hp2 χ hχ hχc F) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  have hG := zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  have hmin := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc hC D.bounded
    γ a hγm hγlo hγhi ha (physicalCutoffGradientLp D hp2 χ hχ hχc F) hG
  have hfield := quadraticField_physicalCutoffGradient_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi χ hχ hχc hwindow F
  rw [hfield] at hmin
  unfold regularPhysicalBoundaryForm HilbertBoundary.projectedBoundaryForm
  rw [HilbertBoundary.boundaryForm_self]
  exact hmin.symm

end WeightedCalderon.WeakProblem

end
