module

public import ScaledBallH10
public import GlobalCutoffBallH10

/-! Radius-correct Sobolev gain for an actual supported H10 element.
The true zero extension is a whole-space H1 graph. Support of its scalar
base constructs an outer-ball H10 graph by weak-derivative uniqueness;
the actual Dirichlet pullback then gives the exact Jacobian norm factors.
The positive constant precedes every measurable domain, center, radius
and state, including in dimension two. No supplied Sobolev inequality,
regularity estimate or derivative-support certificate is an input.
Author: Codex AI. Reuse: pinned PDEAtlas Team
Apache2.0 actual zero extension, restriction, H10 density and ball scaling;
Mathlib native Lp indicator identities and finite Hilbert tuple norms. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal InnerProductSpace Sobolev

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem eLpNorm_restrict_eq_of_ae_zero_off {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (f : X → E) (p : ENNReal) (hz : ∀ᵐ x ∂μ,x∉s → f x=0) :
    eLpNorm f p (μ.restrict s)=eLpNorm f p μ := by
  have he : s.indicator f=ᵐ[μ] f := by
    filter_upwards [hz] with x hx
    by_cases h : x∈s
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h,hx h]
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact eLpNorm_congr_ae he

 theorem exists_supported_H10_scaled_sobolev {n : ℕ} [Fact (0 < n)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ,0<C ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))),MeasurableSet Ω →
      ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),0<R → ∀ U : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉ball P R → baseCoordCLM U x=0) →
      MemLp (baseCoordCLM U) q (domainMeasure n Ω) ∧
      normFactor n (2*R) q*(eLpNorm (baseCoordCLM U) q (domainMeasure n Ω)).toReal≤
        C*normFactor n (2*R) 2*((2*R)*‖wkpGradientCLM U.val‖) := by
  obtain ⟨C,hC,hSob⟩ := exists_scaled_ball_H10_sobolev_factors (n := n) hq2 hq
  refine ⟨C,hC,?_⟩
  intro Ω hΩ P R hR U hzero
  let Z := zeroExtendWkp0 hΩ U
  have hZe : (baseRepresentative Z : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[volume]
      Ω.indicator (baseCoordCLM U : EuclideanSpace ℝ (Fin n) → ℝ) :=
    zeroExtendWkp0_coordinate_apply_ae hΩ U (baseIndex n 1)
  have hz : ∀ᵐ x ∂volume,x∉ball P R → baseRepresentative Z x=0 := by
    have hi : ∀ᵐ x ∂volume,x∈Ω → x∉ball P R → baseCoordCLM U x=0 :=
      (ae_restrict_iff' hΩ).mp hzero
    filter_upwards [hZe,hi] with x hx hu hb
    rw [hx]
    by_cases ho : x∈Ω
    · rw [indicator_of_mem ho,hu ho hb]
    · exact indicator_of_notMem ho _
  obtain ⟨V,hV,hVa⟩ := WeakProblem.exists_global_H1_outer_ball_H10 P R hR Z hz
  have hnorm : eLpNorm (baseCoordCLM V) q (domainMeasure n (ball P (2*R)))=
      eLpNorm (baseCoordCLM U) q (domainMeasure n Ω) := by
    calc
      _=eLpNorm (baseRepresentative Z) q (domainMeasure n (ball P (2*R))) :=
        eLpNorm_congr_ae (hVa (baseIndex n 1))
      _=eLpNorm (baseRepresentative Z) q volume := by
        apply eLpNorm_restrict_eq_of_ae_zero_off isOpen_ball.measurableSet
        filter_upwards [hz] with x hx hxb
        exact hx (fun hb ↦ hxb ((ball_subset_ball (by linarith : R≤2*R)) hb))
      _=eLpNorm (Ω.indicator (baseCoordCLM U : EuclideanSpace ℝ (Fin n) → ℝ)) q volume :=
        eLpNorm_congr_ae hZe
      _=eLpNorm (baseCoordCLM U) q (domainMeasure n Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
  have hgrad : ‖wkpGradientCLM V.val‖≤‖wkpGradientCLM U.val‖ := by
    have hc (i : Fin n) : ‖derivCoordCLM i V‖≤‖derivCoordCLM i U‖ := by
      have hv : derivCoordCLM i V=
          restrictDerivLp (subset_univ (ball P (2*R))) (wkpCoordinateCLM (singleDerivIndex n i) Z) := by
        change wkpCoordinateCLM (singleDerivIndex n i) V.val=_
        rw [hV]
        rfl
      rw [hv]
      calc
        _≤‖wkpCoordinateCLM (singleDerivIndex n i) Z‖ := norm_restrictDerivLp_le _ _
        _=‖derivCoordCLM i U‖ := by
          change ‖wkpCoordinateCLM (singleDerivIndex n i) (zeroExtendWkp0 hΩ U)‖=_
          rw [zeroExtendWkp0_coordinate,Extension.Lp.norm_zeroExtendLp]
          rfl
    have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n))) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
    have hv : ‖wkpGradientCLM V.val‖^2=∑ i : Fin n,‖derivCoordCLM i V‖^2 :=
      Lp.norm_euclideanTuple_sq _
    have hu : ‖wkpGradientCLM U.val‖^2=∑ i : Fin n,‖derivCoordCLM i U‖^2 :=
      Lp.norm_euclideanTuple_sq _
    rw [←hv,←hu] at hs
    nlinarith only [hs,norm_nonneg (wkpGradientCLM V.val),norm_nonneg (wkpGradientCLM U.val)]
  obtain ⟨hm,hs⟩ := hSob P (2*R) (by positivity) V
  refine ⟨?_,?_⟩
  · change eLpNorm (baseCoordCLM U) q (domainMeasure n Ω)<⊤
    rw [←hnorm]
    exact hm
  · rw [hnorm] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgrad (by positivity : 0≤2*R))
      (mul_nonneg hC.le (normFactor_pos (by positivity : 0<2*R) 2).le))

end WeightedCalderon.CriticalRegularity
