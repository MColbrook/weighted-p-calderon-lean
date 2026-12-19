module
public import ActualFiniteResidualLocalScaledSources
public import ActualLiteralFluxCorrectionOriginalWeak
public import ActualSharpPhysicalCorrectionOriginalNoncriticality
/-! Source-only literal all-real-order local nonlinear correction.
Original smooth weight data constructs the finite ansatz and actual
residual. The SAME native-Hh conjugated fixed point gives the SAME
physical correction reading, full original weak p-Laplace equation,
sharp h^(M-n/2) true-gradient bound and original noncriticality.
No forcing bound, extension, inverse, nonlinear estimate, fixed point,
weak equation or representative certificate is supplied.
Codex AI; accepted actual factories reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_all_real_order_local_nonlinear_corrections
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n+2))) (hK : IsCompact K)
    (hKD : K ⊆ (D.carrier : Set (Space (n+2))))
    (hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)) (hm : 3+(n+2)/2 ≤ k+2)
    (M : ℝ) (hM : 1+((n+2:ℕ):ℝ)/2 < M) :
    ∃ J : ℕ,M ≤ (J:ℝ) ∧
    ∃ d : SmoothProfileCoefficients (Fin (n+2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell J
      let theta := finiteAmplitudeFamily d.theta J
      ∃ (C : SlowCoordinateControl 0 1 ell theta) (Ccorr Csharp epsilon : ℝ),
        0<Ccorr ∧ 0<Csharp ∧ 0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
        ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon →
        ∃ hs : |h|<C.radius,
        ∃ G : WkpSpaceOn (n+2) (k+2) 2 U.carrier,
        ∃ r : Space (n+2)→ℝ,ContDiff ℝ 2 r ∧
          r=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier] baseRepresentative G ∧
          localScaledHilbertNorm h G ≤ Ccorr*h^M ∧
          let a := fun y => actualRelativeAmplitude n p hp ell theta C d.corrector J h hh.ne' hs y+r y
          let q := fun y => kappa p*Real.exp
            (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
          NormalizedShiftedFluxTestPairings p h 0 D.carrier q
            (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a) ∧
          (∀ phi : SmoothTest (homeomorphPreimageTestDomain
            (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) D.carrier),
            (∫ x,⟪actualOriginalRelativeFlux p hp ell theta c h a x,
              gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0) ∧
          (∀ y∈D.carrier,‖relativeGradient 0 h r y‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          (∀ y∈D.carrier,
            ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
                (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          ∀ y∈K,waveAmplitude h 0 y/8 <
            ‖gradient (actualComposedRelativeWave p hp ell theta h a)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ := by
  obtain ⟨J,hJ,d,C,eF,heF,heFR,heF1,hForcingAll⟩ :=
    exists_actual_all_real_order_finite_residual_local_scaled_sources U p hp c hc M
  let ell := finiteAmplitudeFamily d.ell J
  let theta := finiteAmplitudeFamily d.theta J
  obtain ⟨W,Kc,C0,R,_hKc,_hC0,_hWR,_hData,chi,_hChi,hFamily⟩ :=
    exists_actual_smooth_domain_literal_flux_corrections U D hDU p hp ell theta C
      d.corrector d.corrector_smooth d.corrector_periodic J c hc
  obtain ⟨f,hf,hf0,L,delta,CE,_hL,_hd,_hCE,EU,eta0,E,Mp,S,Cm,Cr,
    hCm,_hCr,_hSupp,_hOne,_hE,_hMpRead,_hSRead,hAll⟩ := hFamily k hk hm
  obtain ⟨HF,hHF,hForce⟩ := hForcingAll k
  obtain ⟨C2,eT,hC2,heT,heT1,_heTW,_heTR,hFixed⟩ := hAll M HF hM hHF
  let Ccorr := (Cm*Cm)*(2*C2)
  have hCcorr : 0<Ccorr := by dsimp only [Ccorr]; positivity
  obtain ⟨CG,eG,hCG,heG,_heGR,_heG1,hNoncrit⟩ :=
    exists_actual_sharp_physical_correction_original_noncriticality
      U.carrier.isOpen D.carrier.isOpen D.bounded.isCompact_closure hDU
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic J K hK hKD hk hm
      M Ccorr (by linarith) hCcorr.le
  obtain ⟨CRaw,hCRaw,hRaw⟩ :=
    exists_actual_sharp_bound_for_same_scaled_correction_reading
      U.carrier.isOpen D.carrier.isOpen D.bounded.isCompact_closure hDU
      (n:=n+2) (k:=k+1) hk (by simpa only [Nat.add_assoc] using hm)
  let Csharp := max CG (CRaw*Ccorr)
  have hCsharp : 0<Csharp := lt_of_lt_of_le hCG (le_max_left _ _)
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
  refine ⟨J,hJ,d,C,Ccorr,Csharp,epsilon,hCcorr,hCsharp,he,heF'.trans_lt heFR,
    heF'.trans heF1,?_⟩
  intro h hh hhe
  letI : Fact (0<h) := ⟨hh⟩
  obtain ⟨hs,B,_hB,Q,_hQ,_hQRead,hFToCorrection⟩ :=
    hFixed h hh (hhe.trans heT')
  obtain ⟨F,hFRead,hFNorm⟩ := hForce h hh (hhe.trans heF') hs
  obtain ⟨z,_hz,_hFix,hState,r,hr,hRep,_hNWeak,hCorrection⟩ :=
    hFToCorrection F hFNorm
  let G := Mp (E z)
  have hNorm : localScaledHilbertNorm h G ≤ Ccorr*h^M := hState.trans_eq (by dsimp only [Ccorr]; ring)
  have hWeak := hBackground h hh (hhe.trans heB') hs F hFRead r
    (hr.of_le (by norm_num)) hCorrection
  have hGradient := hNoncrit h hh (hhe.trans heG') hs G hNorm r
    (hr.of_le (by norm_num)) hRep
  have hPower : 0 ≤ h^(M-((n+2:ℕ):ℝ)/2) := Real.rpow_nonneg hh.le _
  have hBudget : CRaw*h^(-((n+2:ℕ):ℝ)/2)*localScaledHilbertNorm h G ≤
      Csharp*h^(M-((n+2:ℕ):ℝ)/2) := by
    calc
      _ ≤ CRaw*h^(-((n+2:ℕ):ℝ)/2)*(Ccorr*h^M) :=
        mul_le_mul_of_nonneg_left hNorm (mul_nonneg hCRaw.le (Real.rpow_nonneg hh.le _))
      _ = (CRaw*Ccorr)*h^(M-((n+2:ℕ):ℝ)/2) := by
        rw [show M-((n+2:ℕ):ℝ)/2=(-(((n+2:ℕ):ℝ)/2))+M by ring,Real.rpow_add hh]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hPower
  have hPlain : ∀ y∈D.carrier,‖relativeGradient 0 h r y‖ ≤
      Csharp*h^(M-((n+2:ℕ):ℝ)/2) := by
    intro y hy
    exact (hRaw G r (hr.of_le (by norm_num)) hRep h hh
      (hhe.trans (heF'.trans heF1)) 0 y hy).trans hBudget
  have hJac : ∀ y∈D.carrier,
      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
          (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2) := by
    intro y hy
    exact (hGradient.1 y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hPower)
  exact ⟨hs,G,r,hr,hRep,hNorm,hWeak.1,hWeak.2,hPlain,hJac,hGradient.2⟩

end WeightedCalderon.Nonlinear
end
