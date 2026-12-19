module
public import ActualSmoothDomainLocalNonlinearFlux
public import ActualSmoothDomainLiteralCorrectorMultipliers
public import ActualConjugatedScaledSobolevRightInverse
public import ActualNativeHhLiteralConjugatedCorrection
public import ActualNativeHhLiteralConjugatedBallBehavior
public import ActualLiteralConjugatedCorrectionThreshold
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

theorem exists_actual_smooth_domain_conjugated_correction_ball_behavior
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
                    ∀ phi : SmoothTest U.carrier,
                      let q : Space (n+2)→ℝ := fun y => kappa p*Real.exp
                        (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
                      let flux := actualNonlinearRemainderFluxField p hp ell theta C v J c
                        h hh.ne' hs r
                      Integrable (normalizedVectorFluxTestIntegrand p h 0 q flux phi) volume ∧
                        Integrable (fun y => baseRepresentative (N (Mp (E z))) y*phi y) volume ∧
                        (∫ y,normalizedVectorFluxTestIntegrand p h 0 q flux phi y)=
                          ∫ y,baseRepresentative (N (Mp (E z))) y*phi y := by
  obtain ⟨W,Kc,C0,R,hKc,hC0,hWR,_hCeq,hData,hRFamily⟩ :=
    exists_actual_conjugated_scaled_Sobolev_right_inverse
      U.carrier (D.carrier : Set (Space (n+2))) p hp ell theta C v hv hvp J c hc
      U.bounded D.carrier.isOpen D.bounded.isCompact_closure hDU
  obtain ⟨chi,hChi,eN,heN,heNR,heN1,hNFamily⟩ :=
    exists_actual_smooth_domain_local_nonlinearity_with_flux U p hp ell theta C v hv hvp J c hc
  refine ⟨W,Kc,C0,R,hKc,hC0,hWR,hData,chi,hChi,?_⟩
  intro k hk hm
  obtain ⟨Cr,hCr,hQFamily⟩ := hRFamily k
  obtain ⟨f,hf,hf0,L,delta,_CF,CE,hL,hd,_hd1,_hCF,hCE,EU,
    hEU,hEUBound,hActual⟩ := hNFamily k hk hm
  obtain ⟨eta0,hSupp,hOne,E,_P,Mp,S,Cm,hCm,hE,hMpRead,hSRead,_hInv,hOps⟩ :=
    exists_actual_smooth_domain_literal_corrector_multipliers (k:=k) D U.carrier
      U.bounded.isCompact_closure hDU
      (quadraticPhase Kc (0 : Fin (n+2))) (quadraticPhase_contDiff Kc 0)
  refine ⟨f,hf,hf0,L,delta,CE,hL,hd,hCE,EU,hEU,hEUBound,eta0,E,Mp,S,Cm,Cr,
    hCm,hCr,hSupp,hOne,hE,(fun F => (hMpRead F).2),hSRead,?_⟩
  intro mu H hMu hH
  let db := delta/(2*CE)
  let Lb := 2*L*CE^2
  have hdb : 0<db := div_pos hd (mul_pos (by norm_num) hCE)
  have hLb : 0 ≤ Lb := by dsimp only [Lb]; positivity
  let C3 := Cr*Cm*(Lb*(Cm*Cm)^2)
  have hC3 : 0 ≤ C3 := by dsimp only [C3]; positivity
  obtain ⟨C2,et,hC2,het,het1,hThreshold⟩ :=
    exists_actual_literal_conjugated_all_real_order_threshold
      (((n+2:ℕ):ℝ)/2) mu Cr Cm (Cm*Cm) Lb H db hMu hCr.le hCm.le
      (mul_nonneg hCm.le hCm.le) hLb hH hdb
  let epsilon := min eN (min W.radius et)
  have he : 0<epsilon := lt_min heN (lt_min W.radius_pos het)
  have he1 : epsilon ≤ 1 := (min_le_left _ _).trans heN1
  have heW : epsilon ≤ W.radius := (min_le_right _ _).trans (min_le_left _ _)
  have heR : epsilon<C.radius := (min_le_left _ _).trans_lt heNR
  refine ⟨C2,C3,epsilon,hC2,hC3,he,he1,heW,heR,?_⟩
  intro h hh hhe
  letI : Fact (0<h) := ⟨hh⟩
  dsimp only
  have hh1 : h ≤ 1 := hhe.trans he1
  have hhN : h ≤ eN := hhe.trans (min_le_left _ _)
  have hhW : h ≤ W.radius := hhe.trans heW
  have hht : h ≤ et := hhe.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : |h|<C.radius := by rw [abs_of_pos hh]; exact hhe.trans_lt heR
  obtain ⟨B,hB,hN0,hLip,hRead⟩ := hActual h hh hhN hs
  obtain ⟨Q,hQ,hQRead⟩ := hQFamily h hh hhW
  let Np := actualUnrescaledSobolevMap h hh
    (fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b)
  let N := actualLocalExtendedNonlinearity
    (U.carrier : Set (Space (n+2))) U.carrier.isOpen EU Np
  have hpw : 0 ≤ h^(-((n+2:ℕ):ℝ)/2) := Real.rpow_nonneg hh.le _
  have hNball : ∀ rr : ℝ,0 ≤ rr → h^(-((n+2:ℕ):ℝ)/2)*rr ≤ db →
      ∀ A B0 : WkpSpaceOn (n+2) (k+2) 2 U.carrier,
        localScaledHilbertNorm h A ≤ rr → localScaledHilbertNorm h B0 ≤ rr →
        localScaledHilbertNorm h (N A-N B0) ≤
          (Lb*h^(-((n+2:ℕ):ℝ)/2))*rr*localScaledHilbertNorm h (A-B0) := by
    intro rr hrr hDomain A B0 hA hB0
    have hSum : localScaledHilbertNorm h A+localScaledHilbertNorm h B0 ≤ 2*rr := by linarith
    have hSmall : h^(-((n+2:ℕ):ℝ)/2)*
        (CE*(localScaledHilbertNorm h A+localScaledHilbertNorm h B0)) ≤ delta := by
      calc
        _ ≤ h^(-((n+2:ℕ):ℝ)/2)*(CE*(2*rr)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hCE.le) hpw
        _ = (2*CE)*(h^(-((n+2:ℕ):ℝ)/2)*rr) := by ring
        _ ≤ (2*CE)*db := mul_le_mul_of_nonneg_left hDomain (by positivity)
        _ = delta := by dsimp only [db]; field_simp
    have hb := hLip A B0 hSmall
    exact (hb.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSum
          (mul_nonneg (mul_nonneg hL (sq_nonneg CE)) hpw))
        (Real.sqrt_nonneg _))).trans_eq (by dsimp only [Lb]; ring)
  have hCB : CE*db=delta/2 := by dsimp only [db]; field_simp
  have hOpsH := hOps h hh.le hh1
  have hth := hThreshold h hh hht
  have hNeg : -(((n+2:ℕ):ℝ)/2) = -((n+2:ℕ):ℝ)/2 := by ring
  rw [hNeg] at hth
  refine ⟨hs,B,hB,hOpsH.1,hOpsH.2.1,hOpsH.2.2,hN0,hLip,Q,hQ,hQRead,?_⟩
  intro F hF
  let rho := 2*C2*h^mu
  have hDom : h^(-((n+2:ℕ):ℝ)/2)*((Cm*Cm)*rho) ≤ db := by
    simpa only [rho] using hth.1
  have hDat : ((Cr/h)*Cm)*(H*h^(mu+1)) ≤ rho/2 := by
    simpa only [rho] using hth.2.2
  have hCon : ((Cr/h)*Cm)*(Lb*(Cm*Cm)^2*h^(-((n+2:ℕ):ℝ)/2))*rho ≤ 1/2 := by
    simpa only [rho] using hth.2.1
  have hBehavior :=
    actual_native_Hh_literal_conjugated_correction_ball_behavior
      (U.carrier : Set (Space (n+2))) (D.carrier : Set (Space (n+2))) h
      (((n+2:ℕ):ℝ)/2) Cr Cm Cm Cm Lb db rho (H*h^(mu+1))
      hCr.le hCm.le hCm.le hCm.le hLb (by dsimp only [rho]; positivity)
      (mul_nonneg hH (Real.rpow_nonneg hh.le _))
      Q S Mp E N F hQ hOpsH.2.2 hOpsH.2.1 hOpsH.1 hF hN0
      (by simpa only [hNeg] using hNball)
      (by simpa only [hNeg] using hDom) hDat (by simpa only [hNeg] using hCon)
  have hCoef :
      ((Cr/h)*Cm)*(Lb*(Cm*Cm)^2*h^(-((n+2:ℕ):ℝ)/2))*rho =
        C3*h^(-1-((n+2:ℕ):ℝ)/2)*rho := by
    rw [show -1-((n+2:ℕ):ℝ)/2 = (-((n+2:ℕ):ℝ)/2)-1 by ring,
      Real.rpow_sub_one hh.ne']
    dsimp only [C3]
    ring
  refine ⟨?_,?_,?_,hBehavior.2.2,?_⟩
  · exact (hBehavior.1.trans hDat).trans_eq (by dsimp only [rho]; ring)
  · exact hCoef.symm.trans_le hCon
  · intro z w hz hw
    have hb := hBehavior.2.1 z w hz hw
    refine ⟨?_,hb.2⟩
    exact hb.1.trans_eq (by rw [hNeg,hCoef])
  obtain ⟨z,hz,_hSharp,hFix,_hUnique⟩ :=
    exists_actual_native_Hh_literal_conjugated_correction
      (U.carrier : Set (Space (n+2))) (D.carrier : Set (Space (n+2))) h
      (((n+2:ℕ):ℝ)/2) Cr Cm Cm Cm Lb db rho (H*h^(mu+1))
      hCr.le hCm.le hCm.le hCm.le hLb (by dsimp only [rho]; positivity)
      (mul_nonneg hH (Real.rpow_nonneg hh.le _))
      Q S Mp E N F hQ hOpsH.2.2 hOpsH.2.1 hOpsH.1 hF hN0
      (by simpa only [hNeg] using hNball)
      (by simpa only [hNeg] using hDom) hDat (by simpa only [hNeg] using hCon)
  refine ⟨z,hz,hFix,?_⟩
  have hState : localScaledHilbertNorm h (Mp (E z)) ≤ (Cm*Cm)*rho := by
    have hLow : localScaledHilbertNorm h (Mp (E z)) ≤
        (Cm*Cm)*localScaledHilbertNorm h z :=
      ((hOpsH.2.1 (E z)).trans
        (mul_le_mul_of_nonneg_left (hOpsH.1 z) hCm.le)).trans_eq (by ring)
    exact hLow.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hCm.le hCm.le))
  refine ⟨hState,?_⟩
  have hSmallState : h^(-((n+2:ℕ):ℝ)/2)*
      (CE*localScaledHilbertNorm h (Mp (E z))) ≤ delta := by
    calc
      _ ≤ h^(-((n+2:ℕ):ℝ)/2)*(CE*((Cm*Cm)*rho)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hState hCE.le) hpw
      _ = CE*(h^(-((n+2:ℕ):ℝ)/2)*((Cm*Cm)*rho)) := by ring
      _ ≤ CE*db := mul_le_mul_of_nonneg_left hDom hCE.le
      _ = delta/2 := hCB
      _ ≤ delta := by linarith
  exact hRead (Mp (E z)) hSmallState

end WeightedCalderon.Nonlinear
end
