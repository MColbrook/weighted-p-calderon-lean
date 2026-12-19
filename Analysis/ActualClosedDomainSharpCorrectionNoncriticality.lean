module
public import ActualSameScaledCorrectionRelativeGradient
public import NoncriticalPerturbation
/-! Sharp SAME-reading correction bounds and true original-wave
noncriticality on the ENTIRE closure of a smaller smooth domain.
Actual gradient continuity extends the uniform open-domain bound;
no compact-inside-the-domain premise is retained.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_closed_domain_sharp_correction_original_noncriticality
    {n k : ℕ} (U D : SmoothBoundedDomain (n+2))
    (hDU : closure (D.carrier : Set (Space (n+2))) ⊆ (U.carrier : Set (Space (n+2))))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (J : ℕ)
    (hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)) (hm : 3+(n+2)/2 ≤ k+2)
    (M H : ℝ) (hM : ((n+2:ℕ):ℝ)/2 < M) (hH : 0 ≤ H) :
    ∃ Csharp epsilon : ℝ,0<Csharp ∧ 0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
      ∀ G : WkpSpaceOn (n+2) (k+2) 2 U.carrier,
        localScaledHilbertNorm h G ≤ H*h^M →
      ∀ r : Space (n+2)→ℝ,ContDiff ℝ 1 r →
        r=ᵐ[SobolevSpace.domainMeasure (n+2) U.carrier] baseRepresentative G →
        (∀ y∈closure (D.carrier : Set (Space (n+2))),
          ‖relativeGradient 0 h r y‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2) ∧
          ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
            (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
              (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
        ∀ y∈closure (D.carrier : Set (Space (n+2))),waveAmplitude h 0 y/8 <
          ‖gradient (actualComposedRelativeWave p hp ell theta h
            (fun z => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs z+r z))
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ := by
  obtain ⟨L,_D,hLip⟩ := correctedFlatten_uniform_bilipschitz n p hp ell theta C
  let eta : ℝ := 1/(8*((L:ℝ)+1))
  have hEta : 0<eta := by dsimp only [eta]; positivity
  obtain ⟨CR,eR,hCR,heR,heR1,hRelative⟩ :=
    exists_actual_same_scaled_correction_relativeGradient_small
      (n:=n+2) (k:=k+1) U.carrier.isOpen D.carrier.isOpen D.bounded.isCompact_closure
      hDU hk (by simpa only [Nat.add_assoc] using hm) M H eta hM hH hEta
  obtain ⟨eN,heN,heNR,_heN1,hNoncrit⟩ :=
    exists_actual_noncritical_C1_perturbation_radius p hp ell theta C v hv hvp J
      (closure (D.carrier : Set (Space (n+2)))) D.bounded.isCompact_closure
  let Csharp := ((L:ℝ)+1)*CR
  have hCsharp : 0<Csharp := mul_pos (by positivity) hCR
  refine ⟨Csharp,min eR eN,hCsharp,lt_min heR heN,
    (min_le_right _ _).trans_lt heNR,(min_le_left _ _).trans heR1,?_⟩
  intro h hh hhe hs G hG r hr hRep
  have hRel := hRelative h hh (hhe.trans (min_le_left _ _)) G hG r hr hRep
  have hCont : Continuous (fun y => ‖relativeGradient 0 h r y‖) :=
    (relativeGradient_continuous_of_contDiff_one h 0 r hr).norm
  have hSmall : ∀ y∈closure (D.carrier : Set (Space (n+2))),
      ‖relativeGradient 0 h r y‖ ≤ eta :=
    closure_minimal (fun y hy => (hRel 0 y hy).2) (isClosed_le hCont continuous_const)
  have hSharp : ∀ y∈closure (D.carrier : Set (Space (n+2))),
      ‖relativeGradient 0 h r y‖ ≤ CR*h^(M-((n+2:ℕ):ℝ)/2) :=
    closure_minimal (fun y hy => (hRel 0 y hy).1) (isClosed_le hCont continuous_const)
  have hJ (y : Space (n+2)) :
      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint‖ ≤ (L:ℝ) := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ (hLip h hh.ne' hs).1
  have hSmallJ (y : Space (n+2)) (hy : y∈closure (D.carrier : Set (Space (n+2)))) :
      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
          (relativeGradient 0 h r y)‖ ≤ (1/8:ℝ) := by
    have hCancel : ((L:ℝ)+1)*eta=(1/8:ℝ) := by dsimp only [eta]; field_simp
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hJ y) (hSmall y hy) (norm_nonneg _) L.coe_nonneg)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ (L:ℝ)+1) hEta.le).trans_eq hCancel)
  refine ⟨?_,hNoncrit h hh (hhe.trans (min_le_right _ _)) hs r hr hSmallJ⟩
  intro y hy
  have hPower : 0 ≤ h^(M-((n+2:ℕ):ℝ)/2) := Real.rpow_nonneg hh.le _
  constructor
  · exact (hSharp y hy).trans
      ((mul_le_mul_of_nonneg_right
        (by nlinarith [L.coe_nonneg] : CR ≤ ((L:ℝ)+1)*CR) hPower))
  · exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hJ y) (hSharp y hy) (norm_nonneg _) L.coe_nonneg)).trans
        ((mul_le_mul_of_nonneg_right
          (by linarith : (L:ℝ) ≤ (L:ℝ)+1) (mul_nonneg hCR.le hPower)).trans_eq (by ring))

end WeightedCalderon.Profile
end
