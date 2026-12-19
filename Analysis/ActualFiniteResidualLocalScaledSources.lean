module
public import LocalizedResidualSobolev
public import WholeSobolevScaling
public import ActualLocalScaledSobolevOperators
/-! Genuine original finite residuals in local physical Hh, including
every real target order. Cutoff, compact sets, all native weak rows
and the uniform bound are constructed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Friedrichs WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_residual_local_scaled_sources
    {n : ℕ} (U : SmoothBoundedDomain (n+2))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c) (J : ℕ) :
    ∃ d : SmoothProfileCoefficients (Fin (n+2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell J
      let theta := finiteAmplitudeFamily d.theta J
      ∃ (C : SlowCoordinateControl 0 1 ell theta) (epsilon : ℝ),
        0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
        ∀ k : ℕ,∃ H : ℝ,0 ≤ H ∧ ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
          ∀ hs : |h|<C.radius,
          ∃ F : WkpSpaceOn (n+2) k 2 U.carrier,
            baseRepresentative F=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
              (fun y => actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
                (actualRelativeAmplitude n p hp ell theta C d.corrector J h hh.ne' hs) y) ∧
            localScaledHilbertNorm h F ≤ H*h^(J+1) := by
  obtain ⟨chi,_hSupp,hOne,_⟩ :=
    TestFunction.exists_eq_one_on_compact isOpen_univ U.bounded.isCompact_closure
      (subset_univ _)
  let Kt := tsupport chi.toFun
  let Ks := (euclideanAverageInverseCLM n p) '' Kt
  have hKt : IsCompact Kt := chi.hasCompactSupport
  have hKs : IsCompact Ks := hKt.image (euclideanAverageInverseCLM n p).continuous
  have hAvg : MapsTo (euclideanAverageInverseCLM n p) Kt Ks :=
    fun y hy => ⟨y,hy,rfl⟩
  obtain ⟨d,C,epsilon,he,heR,he1,hAll⟩ :=
    exists_localized_actual_finite_transformedResidual_sobolev
      p hp c hc Ks Kt hKs hKt hAvg J chi.toFun chi.contDiff chi.hasCompactSupport
      (Subset.refl _)
  refine ⟨d,C,epsilon,he,heR,he1,?_⟩
  intro k
  obtain ⟨H,hH,hForcing⟩ := hAll k
  refine ⟨H,hH,?_⟩
  intro h hh hhe hs
  obtain ⟨G,hRows,hNorm⟩ := hForcing h hh hhe hs
  let F := restrictCLM U.carrier.isOpen.measurableSet
    (subset_univ (U.carrier : Set (Space (n+2)))) G
  have hBase : baseRepresentative G=ᵐ[volume]
      (fun y => chi.toFun y*actualTransformedNonlinearScalar p hp
        (finiteAmplitudeFamily d.ell J) (finiteAmplitudeFamily d.theta J)
        C c h hh.ne' hs (actualRelativeAmplitude n p hp
          (finiteAmplitudeFamily d.ell J) (finiteAmplitudeFamily d.theta J)
          C d.corrector J h hh.ne' hs) y) := by
    simpa only [baseRepresentative,baseIndex_toList,iteratedCoordinateDerivative]
      using hRows (baseIndex (n+2) k)
  have hBaseU : baseRepresentative G=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
      (fun y => chi.toFun y*actualTransformedNonlinearScalar p hp
        (finiteAmplitudeFamily d.ell J) (finiteAmplitudeFamily d.theta J)
        C c h hh.ne' hs (actualRelativeAmplitude n p hp
          (finiteAmplitudeFamily d.ell J) (finiteAmplitudeFamily d.theta J)
          C d.corrector J h hh.ne' hs) y) := ae_restrict_of_ae hBase
  refine ⟨F,?_,?_⟩
  · filter_upwards [restrictDerivLp_apply_ae
      (subset_univ (U.carrier : Set (Space (n+2)))) (wkpBaseCoordinateCLM G),
      hBaseU,ae_restrict_mem U.carrier.isOpen.measurableSet] with y hr hg hy
    have hr' : baseRepresentative F y=baseRepresentative G y := hr
    rw [hr',hg,hOne y (subset_closure hy),one_mul]
  · have hRestr := actual_local_scaled_Hilbert_restrict_le U.carrier.isOpen.measurableSet
      (subset_univ (U.carrier : Set (Space (n+2)))) hh.le G
    exact hRestr.trans (scaledHilbertNorm_le_of_wholeScaled_bound hh G H J hNorm)

theorem exists_actual_all_real_order_finite_residual_local_scaled_sources
    {n : ℕ} (U : SmoothBoundedDomain (n+2))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c) (M : ℝ) :
    ∃ J : ℕ,M ≤ (J:ℝ) ∧
    ∃ d : SmoothProfileCoefficients (Fin (n+2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell J
      let theta := finiteAmplitudeFamily d.theta J
      ∃ (C : SlowCoordinateControl 0 1 ell theta) (epsilon : ℝ),
        0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
        ∀ k : ℕ,∃ H : ℝ,0 ≤ H ∧ ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
          ∀ hs : |h|<C.radius,
          ∃ F : WkpSpaceOn (n+2) k 2 U.carrier,
            baseRepresentative F=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
              (fun y => actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
                (actualRelativeAmplitude n p hp ell theta C d.corrector J h hh.ne' hs) y) ∧
            localScaledHilbertNorm h F ≤ H*h^(M+1) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge M
  obtain ⟨d,C,epsilon,he,heR,he1,hFamily⟩ :=
    exists_actual_finite_residual_local_scaled_sources U p hp c hc J
  refine ⟨J,hJ,d,C,epsilon,he,heR,he1,?_⟩
  intro k
  obtain ⟨H,hH,hF⟩ := hFamily k
  refine ⟨H,hH,?_⟩
  intro h hh hhe hs
  obtain ⟨F,hRead,hNorm⟩ := hF h hh hhe hs
  refine ⟨F,hRead,hNorm.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hH
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hh (hhe.trans he1)
    (by push_cast; linarith)

end WeightedCalderon.Profile
end
