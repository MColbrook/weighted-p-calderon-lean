module
public import ActualSmoothDomainLocalNonlinearFlux
public import ActualSmoothDomainLiteralCorrectorMultipliers
public import ActualConjugatedScaledSobolevRightInverse
public import ActualNativeHhLiteralConjugatedCorrection
public import ActualLiteralConjugatedCorrectionThreshold
public import ActualSmoothDomainConjugatedCorrectionBallBehavior
public import ActualLocalConjugatedFixedPointEquation
public import ActualLocalSobolevTestPairing
public import ActualC1LinearizedFlux
/-! Literal local T_h on the SAME native Hh carrier. Original profile
data constructs R_h, E, eta0, both exponential multipliers and the
actual local nonlinear map. ONE threshold precedes h/states and
works for EVERY real M>1+dimension/2. The forcing's explicit Hh size
is retained, for composition with the actual finite residual factory.
The correction retains a genuine C2 reading and original flux law.
Codex AI; native factories reused unchanged. -/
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

theorem exists_actual_smooth_domain_literal_flux_corrections_with_ball_behavior
    {n : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (J : ℕ)
    (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c) :
    ∃ (W : UniformEllipticFamily (n+2)) (Kc C0 : ℝ)
      (R : ℝ→(LocalL2 U.carrier →L[ℝ] LocalL2 U.carrier)),
      1 ≤ Kc ∧ 0<C0 ∧ W.radius<C.radius ∧
      (∀ h : ℝ,∀ hh : 0<h,∀ hh0 : h ≤ W.radius,
        let s : SmallParameter W.radius := ⟨h,hh,hh0⟩
        ‖R h‖ ≤ C0/(h*Real.sqrt Kc) ∧
        (∀ hs : |h|<C.radius,∀ phi : SmoothTest U.carrier,∀ y∈U.carrier,
          actualTransformedLinearizedScalar p hp ell theta C v J c h hh.ne' hs phi y=
            familyTestOperator W s phi y) ∧
        ∀ (f : LocalL2 U.carrier) (phi : SmoothTest U.carrier),
          (∫ y,R h f y*
            (exponentialConjugation (quadraticPhase Kc (0 : Fin (n+2)))
              (quadraticPhase_contDiff Kc 0) (familyTestAdjoint W s) phi) y
              ∂volume.restrict (U.carrier : Set (Space (n+2))))=
            ∫ y,f y*phi y ∂volume.restrict (U.carrier : Set (Space (n+2)))) ∧
    ∃ chi : NativeTest (n+2),(∀ y∈U.carrier,chi.toFun y=1) ∧
      ∀ k : ℕ,∀ hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ),
      3+(n+2)/2 ≤ k+2 →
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
        ∀ mu H : ℝ,1+((n+2:ℕ):ℝ)/2 < mu → 0 ≤ H →
        ∃ C2 C3 epsilon : ℝ,0<C2 ∧ 0≤C3 ∧ 0<epsilon ∧ epsilon ≤ 1 ∧
          epsilon ≤ W.radius ∧ epsilon<C.radius ∧
          ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
          letI : Fact (0<h) := ⟨hh⟩
          ∃ hs : |h|<C.radius,∃ B : FluxCoefficientGraphs (n+2) k,
            ActualCoefficientRows p hp ell theta C v J c chi.toFun h hh hs B ∧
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
              ∀ F : WkpSpaceOn (n+2) k 2 U.carrier,
                localScaledHilbertNorm h F ≤ H*h^(mu+1) →
                let rho := 2*C2*h^mu
                let T := actualNativeHhLiteralConjugatedMap
                  (U.carrier : Set (Space (n+2))) (D.carrier : Set (Space (n+2)))
                  h Q S Mp E N F
                localScaledHilbertNorm h (T 0) ≤ C2*h^mu ∧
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
                  localScaledHilbertNorm h z ≤ 2*C2*h^mu ∧
                  z=-(show WkpSpaceOn (n+2) (k+2) 2 D.carrier from
                    Q (show ActualLocalScaledSobolev (m:=k) (U.carrier : Set (Space (n+2))) h
                      from S (F+N (Mp (E z))))) ∧
                  localScaledHilbertNorm h (Mp (E z)) ≤ (Cm*Cm)*(2*C2*h^mu) ∧
                  ∃ r : Space (n+2)→ℝ,ContDiff ℝ 2 r ∧
                    r=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier]
                      baseRepresentative (Mp (E z)) ∧
                    (∀ phi : SmoothTest U.carrier,
                      let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
                        (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                      let flux := actualNonlinearRemainderFluxField p hp ell theta C v J c
                        h hh.ne' hs r
                      Integrable (normalizedVectorFluxTestIntegrand p h 0 q flux phi) volume ∧
                        Integrable (fun y => baseRepresentative (N (Mp (E z))) y*phi y) volume ∧
                        (∫ y,normalizedVectorFluxTestIntegrand p h 0 q flux phi y)=
                          ∫ y,baseRepresentative (N (Mp (E z))) y*phi y) ∧
                    ∀ phi : SmoothTest D.carrier,
                      let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
                        (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                      let IL := normalizedVectorFluxTestIntegrand p h 0 q
                        (actualC1LinearizedFluxField p hp ell theta C v J c h hh.ne' hs r) phi
                      let IN := normalizedVectorFluxTestIntegrand p h 0 q
                        (actualNonlinearRemainderFluxField p hp ell theta C v J c h hh.ne' hs r) phi
                      Integrable IL volume ∧ Integrable IN volume ∧
                        Integrable (fun y => baseRepresentative F y*phi y) volume ∧
                        (∫ y,IL y)+(∫ y,IN y)=
                          -functionPairing (baseRepresentative F) phi := by
  obtain ⟨eL,heL,_heLR,_heL1,hBridge⟩ :=
    exists_actual_C1_linearizedFlux_adjoint_bridge
      (Ω:=D.carrier) p hp ell theta C v hv hvp J c hc
      (closure (U.carrier : Set (Space (n+2)))) U.bounded.isCompact_closure
      (fun x hx => subset_closure (hDU (subset_closure hx)))
  obtain ⟨W,Kc,C0,R,hKc,hC0,hWR,hData,chi,hChi,hFamily⟩ :=
    exists_actual_smooth_domain_conjugated_correction_ball_behavior U D hDU
      p hp ell theta C v hv hvp J c hc
  refine ⟨W,Kc,C0,R,hKc,hC0,hWR,hData,chi,hChi,?_⟩
  intro k hk hm
  obtain ⟨f,hf,hf0,L,delta,CE,hL,hd,hCE,EU,hEU,hEUBound,eta0,E,Mp,S,Cm,Cr,
    hCm,hCr,hSupp,hOne,hE,hMRead,hSRead,hAll⟩ := hFamily k hk hm
  refine ⟨f,hf,hf0,L,delta,CE,hL,hd,hCE,EU,hEU,hEUBound,eta0,E,Mp,S,Cm,Cr,
    hCm,hCr,hSupp,hOne,hE,hMRead,hSRead,?_⟩
  intro mu H hMu hH
  obtain ⟨C2,C3,e0,hC2,hC3,he0,he01,he0W,he0R,hFixed⟩ := hAll mu H hMu hH
  let epsilon := min e0 eL
  have he : 0<epsilon := lt_min he0 heL
  have he0' : epsilon ≤ e0 := min_le_left _ _
  refine ⟨C2,C3,epsilon,hC2,hC3,he,he0'.trans he01,he0'.trans he0W,he0'.trans_lt he0R,?_⟩
  intro h hh hhe
  letI : Fact (0<h) := ⟨hh⟩
  dsimp only
  have hh0 : h ≤ e0 := hhe.trans he0'
  have hhW : h ≤ W.radius := hh0.trans he0W
  have hhL : h ≤ eL := hhe.trans (min_le_right _ _)
  let s : SmallParameter W.radius := ⟨h,hh,hhW⟩
  obtain ⟨hs,B,hB,hOpE,hOpM,hOpS,hN0,hLip,Q,hQ,hQRead,hForcing⟩ := hFixed h hh hh0
  refine ⟨hs,B,hB,hOpE,hOpM,hOpS,hN0,hLip,Q,hQ,hQRead,?_⟩
  let Np := actualUnrescaledSobolevMap h hh
    (fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b)
  let N := actualLocalExtendedNonlinearity
    (U.carrier : Set (Space (n+2))) U.carrier.isOpen EU Np
  intro F hF
  obtain ⟨hZero,hCoef,hBallLip,hInvar,z,hz,hFix,hState,r,hr,hRep,hNWeak⟩ := hForcing F hF
  refine ⟨hZero,hCoef,hBallLip,hInvar,z,hz,hFix,hState,r,hr,hRep,hNWeak,?_⟩
  have hAdj := actual_local_adjoint_equation_of_literal_fixed_point
    U.carrier D.carrier (fun x hx => hDU (subset_closure hx))
    U.bounded.isCompact_closure h
    (quadraticPhase Kc (0 : Fin (n+2))) (quadraticPhase_contDiff Kc 0)
    eta0 hOne W s (R h) (hData h hh hhW).2.2 Q hQRead
    E Mp S hE hMRead hSRead N F z hFix r hRep
  have hActualTest : ∀ xi : SmoothTest D.carrier,∀ y∈D.carrier,
      actualTransformedLinearizedScalar p hp ell theta C v J c h hh.ne' hs xi y=
        familyTestOperator W s xi y := by
    intro xi y hy
    let xiU : SmoothTest U.carrier :=
      ⟨(xi : Space (n+2)→ℝ),xi.contDiff,xi.hasCompactSupport,
        fun x hx => hDU (subset_closure (xi.tsupport_subset hx))⟩
    have ha := (hData h hh hhW).2.1 hs xiU y (hDU (subset_closure hy))
    have hxi : (xiU : Space (n+2)→ℝ)=(xi : Space (n+2)→ℝ) := rfl
    simpa only [familyTestOperator,secondOrderTestOperator_apply_atlas,hxi,s] using ha
  intro phi
  have hLin := hBridge h hh hhL hs (familyTestOperator W s) (familyTestAdjoint W s)
    hActualTest (familyTest_pairing_adjoint W s) r (hr.of_le (by norm_num)) phi
  let phiU : SmoothTest U.carrier :=
    ⟨(phi : Space (n+2)→ℝ),phi.contDiff,phi.hasCompactSupport,
      fun x hx => hDU (subset_closure (phi.tsupport_subset hx))⟩
  have hNon := hNWeak phiU
  have hAdd := actual_local_Hk_functionPairing_add U.carrier D.carrier
    (fun x hx => hDU (subset_closure hx)) F (N (Mp (E z))) phi
  have hForceInt := actual_local_Hk_functionPairing_integrable U.carrier D.carrier
    (fun x hx => hDU (subset_closure hx)) F phi
  dsimp only at hLin hNon ⊢
  refine ⟨hLin.1,hNon.1,hForceInt,?_⟩
  have hNonEq :
      (∫ y,normalizedVectorFluxTestIntegrand p h 0
        (fun y => kappa p*Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)))
        (actualNonlinearRemainderFluxField p hp ell theta C v J c h hh.ne' hs r) phi y)=
        functionPairing (baseRepresentative (N (Mp (E z)))) phi := hNon.2.2
  rw [hLin.2,hNonEq]
  have ha := hAdj phi
  rw [hAdd] at ha
  change functionPairing r (familyTestAdjoint W s phi)+
      functionPairing (baseRepresentative (N (Mp (E z)))) phi=
    -functionPairing (baseRepresentative F) phi
  linarith

end WeightedCalderon.Nonlinear
end
