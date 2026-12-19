module

public import CompactBackgroundBounds
public import ClassicalNoncriticalEquation
public import WeakProblemBridge
public import LocalC1TestPairing

/-!
# Actual W^{1,p} membership of a real function smooth near the closed domain

Compactness bounds the value and the canonical gradient in every Lp space.
The true local classical Frechet derivative is its distributional derivative
in every direction. All products in the integration-by-parts identity are
proved integrable; no Sobolev membership or derivative witness is assumed.
Reuse: Mathlib compact bounds and integration, and EllipticPDE's genuine
classical weak derivative theorem (Alejandro Soto Franco, Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace Topology

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem scalar_continuousOn_closure_memLp (D : SmoothBoundedDomain n)
    (u : Space n → ℝ) (hu : ContinuousOn u (closure (D.carrier : Set (Space n)))) (P : ENNReal) :
    MemLp u P (domainMeasure D.carrier) := by
  classical
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  have hm : Measurable ((D.carrier : Set (Space n)).piecewise u (fun _ => 0)) :=
    (hu.mono subset_closure).measurable_piecewise continuousOn_const D.carrier.isOpen.measurableSet
  have hua : AEStronglyMeasurable u (domainMeasure D.carrier) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    simp only [piecewise_eq_of_mem (hi := hx)]
  obtain ⟨N, hN⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hu
  apply MemLp.of_bound hua N
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hN x (subset_closure hx)

set_option maxHeartbeats 2000000 in
theorem hasWeakGradient_of_contDiffOn
    (Ω : TopologicalSpace.Opens (Space n)) (u : Space n → ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ω : Set (Space n))) :
    HasWeakGradient Ω u (gradient u) := by
  have hg := NonlinearRegularity.gradient_contDiffOn_infty
    (Ω : Set (Space n)) Ω.isOpen u hu
  have hweak := EllipticPdes.hasWeakFDerivOn_fderiv (μ := (volume : Measure (Space n)))
    (hu.of_le (by norm_num))
  intro φ v
  have hl : Integrable
      (fun x : Space n => u x * fderiv ℝ (φ : Space n → ℝ) x v) volume := by
    simpa only [functionPairing, derivative_apply] using
      functionPairing_integrable_on_domain u hu.continuousOn (derivative v φ)
  have hgv : ContinuousOn (fun x => ⟪gradient u x, v⟫_ℝ) (Ω : Set (Space n)) :=
    hg.continuousOn.inner continuousOn_const
  have hr : Integrable (fun x : Space n => ⟪gradient u x, v⟫_ℝ * φ x) volume :=
    functionPairing_integrable_on_domain _ hgv φ
  have hdφ : tsupport (fun x => fderiv ℝ (φ : Space n → ℝ) x v) ⊆ (Ω : Set (Space n)) :=
    (tsupport_fderiv_apply_subset ℝ (f := (φ : Space n → ℝ)) v).trans φ.tsupport_subset
  have hid : (∫ x : Space n, u x * fderiv ℝ (φ : Space n → ℝ) x v) =
      -(∫ x : Space n, ⟪gradient u x, v⟫_ℝ * φ x) := by
    simpa only [smul_eq_mul, inner_gradient_left, mul_comm] using
      (hweak v).integral_eq φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  refine ⟨hl.integrableOn, hr.integrableOn, ?_⟩
  change (∫ x, u x * fderiv ℝ (φ : Space n → ℝ) x v
      ∂volume.restrict (Ω : Set (Space n))) =
    -(∫ x, ⟪gradient u x, v⟫_ℝ * φ x ∂volume.restrict (Ω : Set (Space n)))
  rw [SobolevSpace.integral_mul_eq_global_of_tsupport_subset u _ hdφ,
    SobolevSpace.integral_mul_eq_global_of_tsupport_subset (fun x => ⟪gradient u x, v⟫_ℝ)
      (φ : Space n → ℝ) φ.tsupport_subset]
  exact hid

set_option maxHeartbeats 1500000 in
theorem memW1p_of_smooth_near_closure (D : SmoothBoundedDomain n) (p : ℝ)
    (W : TopologicalSpace.Opens (Space n))
    (hΩW : closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)))
    (u : Space n → ℝ) (hu : ContDiffOn ℝ ∞ u (W : Set (Space n))) :
    MemW1p D.carrier p u (gradient u) := by
  have hg := NonlinearRegularity.gradient_contDiffOn_infty
    (W : Set (Space n)) W.isOpen u hu
  exact ⟨scalar_continuousOn_closure_memLp D u (hu.continuousOn.mono hΩW) (ENNReal.ofReal p),
    continuousOn_closure_gradient_memLp D (gradient u) (hg.continuousOn.mono hΩW) (ENNReal.ofReal p),
    hasWeakGradient_of_contDiffOn D.carrier u (hu.mono (subset_closure.trans hΩW))⟩


end WeightedCalderon.Nonlinear
