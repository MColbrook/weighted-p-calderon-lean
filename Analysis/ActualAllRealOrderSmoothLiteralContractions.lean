module
public import ActualLiteralC2WaveSmooth
public import ActualSmoothDomainLocalNonlinearFlux
public import ActualSmoothDomainLiteralCorrectorMultipliers
public import ActualConjugatedScaledSobolevRightInverse
public import ActualNativeHhLiteralConjugatedCorrection
public import ActualLiteralConjugatedCorrectionThreshold
public import ActualSmoothDomainConjugatedCorrectionBallBehavior
public import ActualSmoothDomainLiteralFluxCorrectionBallBehavior
public import ActualLocalConjugatedFixedPointEquation
public import ActualLocalSobolevTestPairing
public import ActualFiniteResidualLocalScaledSources
public import ActualLiteralFluxCorrectionOriginalWeak
public import ActualClosedDomainSharpCorrectionNoncriticality
public import ActualC1LinearizedFlux
/-! Source-only all-real-order correction with quantitative behavior of
the SAME literal native-Hh map. Original smooth log-weight data
constructs the finite ansatz/residual, original inverse, common
extension, eta0, both exponential multipliers and actual local N_h.
T(0), all-ball Lipschitz/half-contraction and invariance precede the
SAME fixed point and its C2 physical reading. Full original weak PDE,
raw/J-adjoint relative-gradient bounds and true noncriticality hold
on ENTIRE closure D. No forcing/operator/solution/readout/PDE or
contraction certificate is supplied.
Codex AI; checked actual factories reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Semiclassical
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_all_real_order_smooth_literal_contractions
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)) (hm : 3+(n+2)/2 ≤ k+2)
    (M : ℝ) (hM : 1+((n+2:ℕ):ℝ)/2 < M) :
    ∃ J : ℕ,M ≤ (J:ℝ) ∧
    ∃ d : SmoothProfileCoefficients (Fin (n+2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell J
      let theta := finiteAmplitudeFamily d.theta J
      ∃ C : SlowCoordinateControl 0 1 ell theta,
    ∃ (W : UniformEllipticFamily (n+2)) (Kc C0 : ℝ)
      (R : ℝ→(LocalL2 U.carrier →L[ℝ] LocalL2 U.carrier)),
      1 ≤ Kc ∧ 0<C0 ∧ W.radius<C.radius ∧
      (∀ h : ℝ,∀ hh : 0<h,∀ hh0 : h ≤ W.radius,
        let s : SmallParameter W.radius := ⟨h,hh,hh0⟩
        ‖R h‖ ≤ C0/(h*Real.sqrt Kc) ∧
        (∀ hs : |h|<C.radius,∀ phi : SmoothTest U.carrier,∀ y∈U.carrier,
          actualTransformedLinearizedScalar p hp ell theta C d.corrector J c h hh.ne' hs phi y=
            familyTestOperator W s phi y) ∧
        ∀ (f : LocalL2 U.carrier) (phi : SmoothTest U.carrier),
          (∫ y,R h f y*
            (exponentialConjugation (quadraticPhase Kc (0 : Fin (n+2)))
              (quadraticPhase_contDiff Kc 0) (familyTestAdjoint W s) phi) y
              ∂volume.restrict (U.carrier : Set (Space (n+2))))=
            ∫ y,f y*phi y ∂volume.restrict (U.carrier : Set (Space (n+2)))) ∧
    ∃ chi : NativeTest (n+2),(∀ y∈U.carrier,chi.toFun y=1) ∧
      ∃ HF : ℝ,0 ≤ HF ∧
      ∃ f : ℝ→ℝ,∃ hf : ContDiff ℝ ∞ f,∃ hf0 : f 0=0,
      ∃ L delta CE : ℝ,0 ≤ L ∧ 0<delta ∧ 0<CE ∧
      ∃ EU : WkpSpaceOn (n+2) (k+2) 2 U.carrier →L[ℝ] WholeHk (n+2) (k+2),
        (∀ F,restrictCLM U.carrier.isOpen.measurableSet (subset_univ _) (EU F)=F) ∧
        (∀ h : ℝ,0 ≤ h → h ≤ 1 → ∀ F,
          scaledHilbertNorm h (EU F) ≤ CE*localScaledHilbertNorm h F) ∧
      ∃ (eta0 : NativeTest (n+2))
        (E : WkpSpaceOn (n+2) (k+2) 2 D.carrier →L[ℝ]
          WkpSpaceOn (n+2) (k+2) 2 U.carrier)
        (Mp : WkpSpaceOn (n+2) (k+2) 2 U.carrier →L[ℝ]
          WkpSpaceOn (n+2) (k+2) 2 U.carrier)
        (S : WkpSpaceOn (n+2) k 2 U.carrier →L[ℝ]
          WkpSpaceOn (n+2) k 2 U.carrier) (Cm Cr : ℝ),
        0<Cm ∧ 0<Cr ∧ tsupport eta0.toFun ⊆ (U.carrier : Set (Space (n+2))) ∧
        (∀ y∈D.carrier,eta0.toFun y=1) ∧
        (∀ F,restrictCLM D.carrier.isOpen.measurableSet
          (fun x hx => hDU (subset_closure hx)) (E F)=F) ∧
        (∀ F,baseRepresentative (Mp F)=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
          (fun y => Real.exp (-quadraticPhase Kc (0 : Fin (n+2)) y)*baseRepresentative F y)) ∧
        (∀ F,baseRepresentative (S F)=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
          (fun y => eta0.toFun y*Real.exp (quadraticPhase Kc (0 : Fin (n+2)) y)*
            baseRepresentative F y)) ∧
        ∃ C2 C3 Ccorr Csharp epsilon : ℝ,0<C2 ∧ 0≤C3 ∧ 0<Ccorr ∧ 0<Csharp ∧ 0<epsilon ∧ epsilon ≤ 1 ∧
          epsilon ≤ W.radius ∧ epsilon<C.radius ∧
          (∀ tau : ℝ,0<tau → ∃ delta : ℝ,0<delta ∧ delta ≤ epsilon ∧
            ∀ h : ℝ,0<h → h ≤ delta →
              Csharp*h^(M-((n+2:ℕ):ℝ)/2) ≤ tau ∧
              C3*h^(-1-((n+2:ℕ):ℝ)/2)*(2*C2*h^M) ≤ tau) ∧
          ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
          letI : Fact (0<h) := ⟨hh⟩
          ∃ hs : |h|<C.radius,∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C d.corrector J c chi.toFun h hh hs B ∧
            let Np := actualUnrescaledSobolevMap h hh
              (fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b)
            let N := actualLocalExtendedNonlinearity
              (U.carrier : Set (Space (n+2))) U.carrier.isOpen EU Np
            (∀ A,localScaledHilbertNorm h (E A) ≤ Cm*localScaledHilbertNorm h A) ∧
            (∀ A,localScaledHilbertNorm h (Mp A) ≤ Cm*localScaledHilbertNorm h A) ∧
            (∀ A,localScaledHilbertNorm h (S A) ≤ Cm*localScaledHilbertNorm h A) ∧
            N 0=0 ∧
            (∀ A B0 : WkpSpaceOn (n+2) (k+2) 2 U.carrier,
              h^(-((n+2:ℕ):ℝ)/2)*
                (CE*(localScaledHilbertNorm h A+localScaledHilbertNorm h B0)) ≤ delta →
              localScaledHilbertNorm h (N A-N B0) ≤
                (L*CE^2)*h^(-((n+2:ℕ):ℝ)/2)*
                  (localScaledHilbertNorm h A+localScaledHilbertNorm h B0)*
                    localScaledHilbertNorm h (A-B0)) ∧
            ∃ Q : ActualLocalScaledSobolev (m:=k) (U.carrier : Set (Space (n+2))) h →L[ℝ]
              ActualLocalScaledSobolev (m:=k+2) (D.carrier : Set (Space (n+2))) h,
              ‖Q‖ ≤ Cr/h ∧
              (∀ F : ActualLocalScaledSobolev (m:=k) (U.carrier : Set (Space (n+2))) h,
                wkpBaseCoordinateCLM (show WkpSpaceOn (n+2) (k+2) 2 D.carrier from Q F)=
                  restrictDerivLp (fun x hx => hDU (subset_closure hx))
                    (R h (wkpBaseCoordinateCLM
                      (show WkpSpaceOn (n+2) k 2 U.carrier from F)))) ∧
              ∃ F : WkpSpaceOn (n+2) k 2 U.carrier,
                baseRepresentative F=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
                  (fun y => actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
                    (actualRelativeAmplitude n p hp ell theta C d.corrector J h hh.ne' hs) y) ∧
                localScaledHilbertNorm h F ≤ HF*h^(M+1) ∧
                let rho := 2*C2*h^M
                let T := actualNativeHhLiteralConjugatedMap
                  (U.carrier : Set (Space (n+2))) (D.carrier : Set (Space (n+2)))
                  h Q S Mp E N F
                localScaledHilbertNorm h (T 0) ≤ C2*h^M ∧
                C3*h^(-1-((n+2:ℕ):ℝ)/2)*rho ≤ 1/2 ∧
                (∀ z w : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
                  localScaledHilbertNorm h z ≤ rho → localScaledHilbertNorm h w ≤ rho →
                  localScaledHilbertNorm h (T z-T w) ≤
                    C3*h^(-1-((n+2:ℕ):ℝ)/2)*rho*localScaledHilbertNorm h (z-w) ∧
                  localScaledHilbertNorm h (T z-T w) ≤
                    (1/2:ℝ)*localScaledHilbertNorm h (z-w)) ∧
                (∀ z : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
                  localScaledHilbertNorm h z ≤ rho → localScaledHilbertNorm h (T z) ≤ rho) ∧
                ∃ z : WkpSpaceOn (n+2) (k+2) 2 D.carrier,
                  localScaledHilbertNorm h z ≤ rho ∧ z=T z ∧
                  localScaledHilbertNorm h (Mp (E z)) ≤ (Cm*Cm)*rho ∧
                  ∃ r : Space (n+2)→ℝ,ContDiff ℝ 2 r ∧
                    r=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
                      baseRepresentative (Mp (E z)) ∧
                    localScaledHilbertNorm h (Mp (E z)) ≤ Ccorr*h^M ∧
                    let a := fun y => actualRelativeAmplitude n p hp ell theta C
                      d.corrector J h hh.ne' hs y+r y
                    let q := fun y => kappa p*Real.exp
                      (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                    NormalizedShiftedFluxTestPairings p h 0 D.carrier q
                      (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a) ∧
                    (∀ phi : SmoothTest (homeomorphPreimageTestDomain
                      (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) D.carrier),
                      (∫ x,⟪actualOriginalRelativeFlux p hp ell theta c h a x,
                        gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0) ∧
                    (∀ y∈closure (D.carrier : Set (Space (n+2))),
                      ‖relativeGradient 0 h r y‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
                    (∀ y∈closure (D.carrier : Set (Space (n+2))),
                      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
                        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
                          (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
                    (∀ y∈closure (D.carrier : Set (Space (n+2))),waveAmplitude h 0 y/8 <
                      ‖gradient (actualComposedRelativeWave p hp ell theta h a)
                        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖) ∧
                    let w := actualComposedRelativeWave p hp ell theta h a
                    let V := homeomorphPreimageTestDomain
                      (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) D.carrier
                    ContDiffOn ℝ ∞ w (V : Set (Space (n+2))) ∧
                    (∀ x∈V,0<‖gradient w x‖) ∧
                    ∀ x∈V,(∑ i : Fin (n+2),PDE.partialDeriv i
                      (fun y => Real.exp (c y)*‖gradient w y‖^(p-2)*gradient w y i) x)=0 := by
  obtain ⟨J,hJ,d,C,eF,heF,heFR,heF1,hForcingAll⟩ :=
    exists_actual_all_real_order_finite_residual_local_scaled_sources U p hp c hc M
  let ell := finiteAmplitudeFamily d.ell J
  let theta := finiteAmplitudeFamily d.theta J
  obtain ⟨W,Kc,C0,R,hKc,hC0,hWR,hData,chi,hChi,hFamily⟩ :=
    exists_actual_smooth_domain_literal_flux_corrections_with_ball_behavior U D hDU
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic J c hc
  obtain ⟨f,hf,hf0,L,delta,CE,hL,hd,hCE,EU,hEU,hEUBound,eta0,E,Mp,S,Cm,Cr,
    hCm,hCr,hSupp,hOne,hE,hMRead,hSRead,hAll⟩ := hFamily k hk hm
  obtain ⟨HF,hHF,hForce⟩ := hForcingAll k
  obtain ⟨C2,C3,eT,hC2,hC3,heT,heT1,heTW,heTR,hFixed⟩ := hAll M HF hM hHF
  let Ccorr := (Cm*Cm)*(2*C2)
  have hCcorr : 0<Ccorr := by dsimp only [Ccorr]; positivity
  obtain ⟨CG,eG,hCG,heG,_heGR,_heG1,hClosed⟩ :=
    exists_actual_closed_domain_sharp_correction_original_noncriticality U D hDU
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic J hk hm
      M Ccorr (by linarith) hCcorr.le
  obtain ⟨eB,heB,_heBR,_heB1,hBackground⟩ :=
    exists_actual_literal_flux_correction_original_weak_equation (k:=k) U D
      (fun x hx => hDU (subset_closure hx))
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic J c hc
  let epsilon := min eF (min eT (min eG eB))
  have he : 0<epsilon := lt_min heF (lt_min heT (lt_min heG heB))
  have heF' : epsilon ≤ eF := min_le_left _ _
  have heT' : epsilon ≤ eT := (min_le_right _ _).trans (min_le_left _ _)
  have heG' : epsilon ≤ eG :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heB' : epsilon ≤ eB :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDecay : ∀ tau : ℝ,0<tau → ∃ delta : ℝ,0<delta ∧ delta ≤ epsilon ∧
      ∀ h : ℝ,0<h → h ≤ delta →
        CG*h^(M-((n+2:ℕ):ℝ)/2) ≤ tau ∧
        C3*h^(-1-((n+2:ℕ):ℝ)/2)*(2*C2*h^M) ≤ tau := by
    intro tau htau
    obtain ⟨eg,heg,_heg1,hgSmall⟩ :=
      exists_actual_positive_rpow_threshold CG (M-((n+2:ℕ):ℝ)/2) tau
        (by linarith) htau
    obtain ⟨el,hel,_hel1,hlSmall⟩ :=
      exists_actual_positive_rpow_threshold (2*C3*C2) (M-1-((n+2:ℕ):ℝ)/2) tau
        (by linarith) htau
    refine ⟨min epsilon (min eg el),lt_min he (lt_min heg hel),min_le_left _ _,?_⟩
    intro h hh hhd
    refine ⟨hgSmall h hh (hhd.trans ((min_le_right _ _).trans (min_le_left _ _))),?_⟩
    calc
      _ = (2*C3*C2)*h^(M-1-((n+2:ℕ):ℝ)/2) := by
        rw [show M-1-((n+2:ℕ):ℝ)/2=(-1-((n+2:ℕ):ℝ)/2)+M by ring,Real.rpow_add hh]
        ring
      _ ≤ tau := hlSmall h hh (hhd.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨J,hJ,d,C,W,Kc,C0,R,hKc,hC0,hWR,hData,chi,hChi,HF,hHF,
    f,hf,hf0,L,delta,CE,hL,hd,hCE,EU,hEU,hEUBound,eta0,E,Mp,S,Cm,Cr,
    hCm,hCr,hSupp,hOne,hE,hMRead,hSRead,C2,C3,Ccorr,CG,epsilon,
    hC2,hC3,hCcorr,hCG,he,heF'.trans heF1,heT'.trans heTW,heF'.trans_lt heFR,hDecay,?_⟩
  intro h hh hhe
  letI : Fact (0<h) := ⟨hh⟩
  obtain ⟨hs,B,hB,hOpE,hOpM,hOpS,hN0,hLip,Q,hQ,hQRead,hFToCorrection⟩ :=
    hFixed h hh (hhe.trans heT')
  obtain ⟨F,hFRead,hFNorm⟩ := hForce h hh (hhe.trans heF') hs
  obtain ⟨hZero,hCoef,hBallLip,hInvar,z,hz,hFix,hState,r,hr,hRep,_hNWeak,hCorrection⟩ :=
    hFToCorrection F hFNorm
  let G := Mp (E z)
  have hNorm : localScaledHilbertNorm h G ≤ Ccorr*h^M :=
    hState.trans_eq (by dsimp only [Ccorr]; ring)
  have hWeak := hBackground h hh (hhe.trans heB') hs F hFRead r
    (hr.of_le (by norm_num)) hCorrection
  have hClosure := hClosed h hh (hhe.trans heG') hs G hNorm r
    (hr.of_le (by norm_num)) hRep
  refine ⟨hs,B,hB,hOpE,hOpM,hOpS,hN0,hLip,Q,hQ,hQRead,
    F,hFRead,hFNorm,hZero,hCoef,hBallLip,hInvar,
    z,hz,hFix,hState,r,hr,hRep,hNorm,hWeak.1,hWeak.2,?_,?_,hClosure.2,?_⟩
  · intro y hy
    exact (hClosure.1 y hy).1
  · intro y hy
    exact (hClosure.1 y hy).2
  · exact actual_literal_C2_wave_smooth_of_weak_and_gradient_floor
      D.carrier p hp ell theta C d.corrector d.corrector_smooth J c hc h hh hs r hr
      hWeak.2 (fun y hy => hClosure.2 y (subset_closure hy))

end WeightedCalderon.Nonlinear
end
