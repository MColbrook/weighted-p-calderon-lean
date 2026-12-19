module

public import SmoothBallPoincare
public import UniformTensorBounds
public import WeightedGradientSpace
public import WeakProblemBridge

/-! Actual local unweighted gradient energy is controlled by the original
superquadratic weighted energy of a genuine compact zero-trace test. Only
the portion of the observation set inside Omega needs a noncritical band.
The classical test gradient vanishes outside Omega, so no exterior bound
on the background or weight is assumed. Integrability is proved from the
actual compact test and bounded-domain coefficients. This supplies the
ellipticity input for anchored ball propagation, not an assumed anchoring
or source-solution certificate. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.AnchoredBall

open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient

variable {m : ℕ}

 theorem test_local_gradient_energy_le_weighted
    (D : SmoothBoundedDomain (m + 1)) (p c C δ N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (V : Set (Space (m + 1))) (hV : MeasurableSet V)
    (hwindow : ∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ V, δ ≤ ‖a x‖)
    (φ : SmoothTest D.carrier) :
    Integrable (fun x => ‖tensorSqrt p (γ x) (a x)
      (gradient (φ : Space (m + 1) → ℝ) x)‖ ^ 2) (domainMeasure D.carrier) ∧
      (∫ x in V, ‖gradient (φ : Space (m + 1) → ℝ) x‖ ^ 2) ≤
        (uniformTensorLower p c δ N)⁻¹ *
          ∫ x, ‖tensorSqrt p (γ x) (a x)
            (gradient (φ : Space (m + 1) → ℝ) x)‖ ^ 2 ∂domainMeasure D.carrier := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  let g := gradient (φ : Space (m + 1) → ℝ)
  let Q : Space (m + 1) → ℝ := fun x => ‖tensorSqrt p (γ x) (a x) (g x)‖ ^ 2
  let α := uniformTensorLower p c δ N
  have hp1 : 1 < p := by linarith
  have hα : 0 < α := uniformTensorLower_pos p c δ N hp1 hc hδ hN
  have hφ1 : ContDiff ℝ 1 (φ : Space (m + 1) → ℝ) := φ.contDiff.of_le (by simp)
  have hgc : Continuous g :=
    (InnerProductSpace.toDual ℝ (Space (m + 1))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hgsupp : HasCompactSupport g :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : StrongDual ℝ (Space (m + 1)) => (InnerProductSpace.toDual ℝ (Space (m + 1))).symm L)
        (by simp)
  have hgz (x : Space (m + 1)) (hx : x ∉ D.carrier) : g x = 0 := by
    have hs : x ∉ tsupport (φ : Space (m + 1) → ℝ) := fun h => hx (φ.tsupport_subset h)
    simp only [g, gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero]
  have hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (lt_of_lt_of_le hc (hγlo x hx)).le
  have hγupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hγhi x hx
  have haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hahi x hx
  have haLp : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier) := MemLp.of_bound ham N haBound
  have hgLp : MemLp g (ENNReal.ofReal p) (domainMeasure D.carrier) := hgc.memLp_of_hasCompactSupport hgsupp
  have hwLp := tensorSqrt_memLp_two p C hp hC γ a g hγm hγnonneg hγupper haLp hgLp
  have hQi : Integrable Q (domainMeasure D.carrier) :=
    (memLp_two_iff_integrable_sq_norm hwLp.aestronglyMeasurable).mp hwLp
  have hQzero (x : Space (m + 1)) (hx : x ∉ D.carrier) : Q x = 0 := by
    simp only [Q, hgz x hx, map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hQind : (D.carrier : Set (Space (m + 1))).indicator Q = Q := by
    funext x
    by_cases hx : x ∈ D.carrier
    · exact indicator_of_mem hx Q
    · rw [indicator_of_notMem hx, hQzero x hx]
  have hQglobal : Integrable Q volume := by
    have hh := (integrable_indicator_iff D.carrier.isOpen.measurableSet).mpr hQi
    rwa [hQind] at hh
  have hQint : (∫ x, Q x) = ∫ x, Q x ∂domainMeasure D.carrier := by
    calc
      _ = ∫ x, (D.carrier : Set (Space (m + 1))).indicator Q x := congrArg (fun f => ∫ x, f x) hQind.symm
      _ = _ := integral_indicator D.carrier.isOpen.measurableSet
  have hgi : Integrable (fun x => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).mp
      (hgc.memLp_of_hasCompactSupport hgsupp : MemLp g 2 volume)
  have hlower (x : Space (m + 1)) (hx : x ∈ V) : α * ‖g x‖ ^ 2 ≤ Q x := by
    by_cases hxΩ : x ∈ D.carrier
    · have hδx := hwindow x ⟨hxΩ, hx⟩
      have hnz : a x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ hδx))
      have hγx : 0 ≤ γ x := (lt_of_lt_of_le hc (hγlo x hxΩ)).le
      have hb := (fluxDerivative_bounds p (γ x) hγx (a x) (g x) hnz).1
      have hlo := (uniformTensor_coefficient_bounds p c C δ N (γ x) hp1 hc hC hδ hN
        (a x) (hγlo x hxΩ) (hγhi x hxΩ) hδx (hahi x hxΩ)).1
      calc
        _ ≤ (γ x * ‖a x‖ ^ (p - 2) * min 1 (p - 1)) * ‖g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
        _ ≤ ⟪g x, fluxDerivative p (γ x) (a x) (g x)⟫_ℝ := hb
        _ = _ := (tensorSqrt_norm_sq p (γ x) hp1 hγx (a x) (g x)).symm
    · simp only [hgz x hxΩ, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, hQzero x hxΩ, le_refl]
  have hbound : α * (∫ x in V, ‖g x‖ ^ 2) ≤ ∫ x in V, Q x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hgi.integrableOn.const_mul α) hQglobal.integrableOn hV hlower
  have hVQ : (∫ x in V, Q x) ≤ ∫ x, Q x := by
    simpa only [Measure.restrict_univ] using
      (setIntegral_mono_set (s := V) (t := Set.univ) hQglobal.integrableOn
        (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall (subset_univ V)))
  refine ⟨hQi, ?_⟩
  exact (le_inv_mul_iff₀ hα).mpr (hbound.trans (hVQ.trans_eq hQint))

end WeightedCalderon.AnchoredBall

end
