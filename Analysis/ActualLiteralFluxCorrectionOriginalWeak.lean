module
public import ActualSmoothDomainLiteralFluxCorrection
public import ActualBaselineResidualPairing
public import ContinuousFluxPairing
public import FluxWeakSum
/-! Add back the genuine original finite baseline. The literal
correction's linear and nonlinear weak terms cancel the constructed
residual, and the actual C1 Piola equivalence gives the original
weighted p-Laplace equation. No perturbed noncriticality or classical
flux differentiability certificate is needed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_literal_flux_correction_original_weak_equation
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (J : ℕ)
    (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
      ∀ F : WkpSpaceOn (n+2) k 2 U.carrier,
        baseRepresentative F=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
          (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
            (actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs)) →
      ∀ r : Space (n+2)→ℝ,ContDiff ℝ 1 r →
      (∀ phi : SmoothTest D.carrier,
        let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
        let IL := normalizedVectorFluxTestIntegrand p h 0 q
          (actualC1LinearizedFluxField p hp ell theta C v J c h hh.ne' hs r) phi
        let IN := normalizedVectorFluxTestIntegrand p h 0 q
          (actualNonlinearRemainderFluxField p hp ell theta C v J c h hh.ne' hs r) phi
        Integrable IL volume ∧ Integrable IN volume ∧
          Integrable (fun y => baseRepresentative F y*phi y) volume ∧
          (∫ y,IL y)+(∫ y,IN y)= -functionPairing (baseRepresentative F) phi) →
      let a := fun y => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs y+r y
      let q := fun y => kappa p*Real.exp
        (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
      NormalizedShiftedFluxTestPairings p h 0 D.carrier q
        (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a) ∧
      ∀ phi : SmoothTest (homeomorphPreimageTestDomain
        (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) D.carrier),
        (∫ x,⟪actualOriginalRelativeFlux p hp ell theta c h a x,
          gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0 := by
  obtain ⟨epsilon,he,heR,he1,hBaseline⟩ :=
    exists_actual_baselineResidual_weak_pairing (Ω:=D.carrier)
      p hp ell theta C v hv hvp J c hc
      (closure (D.carrier : Set (Space (n+2)))) D.bounded.isCompact_closure subset_closure
  refine ⟨epsilon,he,heR,he1,?_⟩
  intro h hh hhe hs F hF r hr hCorrection
  let app := actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs
  let a := fun y => app y+r y
  let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
  let F0 := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs app
  let FL := actualC1LinearizedFluxField p hp ell theta C v J c h hh.ne' hs r
  let Fa := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C
    v hv J h hh.ne' hs
  have ha : ContDiff ℝ 1 a := (happ.of_le (by norm_num)).add hr
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n+2) => kappa p)).mul
      (hc.comp (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hs)).exp
  have hqn : ∀ y,q y ≠ 0 := fun y => mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have hF0 : Continuous F0 :=
    actualTransformedRelativeFlux_continuous_of_contDiff_one p hp ell theta C c hc
      h hh.ne' hs app (happ.of_le (by norm_num))
  have hz (phi : SmoothTest D.carrier) :
      (∫ y,normalizedVectorFluxTestIntegrand p h 0 q Fa phi y)=0 := by
    have hb := hBaseline h hh hhe hs phi
    have hc := hCorrection phi
    have hFImp : ∀ᵐ y ∂volume,y∈U.carrier →
        baseRepresentative F y=actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs app y :=
      (ae_restrict_iff' U.carrier.isOpen.measurableSet).mp hF
    have hPair : functionPairing (baseRepresentative F) phi=
        functionPairing (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs app) phi := by
      apply integral_congr_ae
      filter_upwards [hFImp] with y hy
      by_cases hD : y∈D.carrier
      · rw [hy (hDU hD)]
      · have hp0 : phi y=0 := image_eq_zero_of_notMem_tsupport
          (fun ht => hD (phi.tsupport_subset ht))
        simp only [hp0,mul_zero]
    have hI0 := normalizedVectorFluxTestIntegrand_integrable_of_continuous
      p h 0 q hq hqn F0 hF0 phi
    have hSum := normalizedVectorFluxTest_remainder_pairing p h 0 q Fa F0 FL phi
      hI0 hc.1 hc.2.1
    have hRFun : (fun y => Fa y-F0 y-FL y)=
        actualNonlinearRemainderFluxField p hp ell theta C v J c h hh.ne' hs r := rfl
    have hSumEq := hSum.2
    rw [hRFun,hb] at hSumEq
    have hCor := hc.2.2.2
    rw [hPair] at hCor
    linarith
  have hNorm : NormalizedShiftedFluxTestPairings p h 0 D.carrier q Fa := by
    intro phi hphi hc hsupp
    let psi : SmoothTest D.carrier := ⟨phi,hphi,hc,hsupp⟩
    have hzero := hz psi
    change (∫ y,-⟪Fa y,h • gradient (fun z => phi z/q z) y-
      ((p-1)*(phi y/q y)) • EuclideanSpace.basisFun (Fin (n+2)) ℝ 0⟫_ℝ)=0 at hzero
    rw [integral_neg] at hzero
    exact neg_eq_zero.mp hzero
  refine ⟨hNorm,?_⟩
  exact (actual_normalized_nonlinear_weak_equation_iff_of_differentiable
    p hp ell theta C c hc h hh hs a (ha.differentiable (by norm_num)) D.carrier).mpr hNorm

end WeightedCalderon.Nonlinear
end
