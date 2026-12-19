module
public import ActualFiniteResidualLocalScaledSources
public import ActualLiteralFluxCorrectionOriginalWeak
public import ActualSharpPhysicalCorrectionOriginalNoncriticality
public import ActualAllRealOrderLocalNonlinearCorrection
public import ActualClosedDomainSharpCorrectionNoncriticality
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

theorem exists_actual_all_real_order_closed_nonlinear_corrections
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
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
          (∀ y∈closure (D.carrier : Set (Space (n+2))),‖relativeGradient 0 h r y‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          (∀ y∈closure (D.carrier : Set (Space (n+2))),
            ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
                (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
          ∀ y∈closure (D.carrier : Set (Space (n+2))),waveAmplitude h 0 y/8 <
            ‖gradient (actualComposedRelativeWave p hp ell theta h a)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ := by
  obtain ⟨J,hJ,d,C,Ccorr,C0,e0,hCcorr,hC0,he0,he0R,he01,hCore⟩ :=
    exists_actual_all_real_order_local_nonlinear_corrections U D hDU p hp c hc
      (∅ : Set (Space (n+2))) isCompact_empty (empty_subset _) hk hm M hM
  let ell := finiteAmplitudeFamily d.ell J
  let theta := finiteAmplitudeFamily d.theta J
  obtain ⟨CG,eG,hCG,heG,_heGR,_heG1,hClosed⟩ :=
    exists_actual_closed_domain_sharp_correction_original_noncriticality U D hDU
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic J hk hm
      M Ccorr (by linarith) hCcorr.le
  let Csharp := max C0 CG
  have hCsharp : 0<Csharp := lt_of_lt_of_le hC0 (le_max_left _ _)
  let epsilon := min e0 eG
  have he : 0<epsilon := lt_min he0 heG
  refine ⟨J,hJ,d,C,Ccorr,Csharp,epsilon,hCcorr,hCsharp,he,
    (min_le_left _ _).trans_lt he0R,(min_le_left _ _).trans he01,?_⟩
  intro h hh hhe
  obtain ⟨hs,G,r,hr,hRep,hNorm,hWeak,hOrig,_hPlain,_hJac,_hEmpty⟩ :=
    hCore h hh (hhe.trans (min_le_left _ _))
  have hAll := hClosed h hh (hhe.trans (min_le_right _ _)) hs G hNorm r
    (hr.of_le (by norm_num)) hRep
  have hPower : 0 ≤ h^(M-((n+2:ℕ):ℝ)/2) := Real.rpow_nonneg hh.le _
  refine ⟨hs,G,r,hr,hRep,hNorm,hWeak,hOrig,?_,?_,hAll.2⟩
  · intro y hy
    exact ((hAll.1 y hy).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hPower)
  · intro y hy
    exact ((hAll.1 y hy).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hPower)

end WeightedCalderon.Nonlinear
end
