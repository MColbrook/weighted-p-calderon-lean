module
public import ActualSameScaledCorrectionRelativeGradient
public import NoncriticalPerturbation
/-! The literal sharp D145 exponent controls the true original-wave
gradient for the SAME physical correction reading. Uniform actual
Jacobian bounds and the proved background floor supply a threshold
before h and all states. The exact Hh correction size remains an
explicit reusable input, supplied by the literal fixed point.
Codex AI; original noncriticality parent reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_sharp_physical_correction_original_noncriticality
    {n k : ℕ} {Ω V : Set (Space (n+2))}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (J : ℕ)
    (K : Set (Space (n+2))) (hK : IsCompact K) (hKV : K ⊆ V)
    (hk : ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)) (hm : 3+(n+2)/2 ≤ k+2)
    (M D : ℝ) (hM : ((n+2:ℕ):ℝ)/2 < M) (hD : 0 ≤ D) :
    ∃ Csharp epsilon : ℝ,0<Csharp ∧ 0<epsilon ∧ epsilon<C.radius ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,∀ hh : 0<h,h ≤ epsilon → ∀ hs : |h|<C.radius,
      ∀ U : WkpSpaceOn (n+2) (k+2) 2 Ω,localScaledHilbertNorm h U ≤ D*h^M →
      ∀ r : Space (n+2)→ℝ,ContDiff ℝ 1 r →
        r=ᵐ[SobolevSpace.domainMeasure (n+2) Ω] baseRepresentative U →
        (∀ y∈V,
          ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
            (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
              (relativeGradient 0 h r y)‖ ≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
        ∀ y∈K,waveAmplitude h 0 y/8 <
          ‖gradient (actualComposedRelativeWave p hp ell theta h
            (fun z => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs z+r z))
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ := by
  obtain ⟨L,_D,hLip⟩ := correctedFlatten_uniform_bilipschitz n p hp ell theta C
  let eta : ℝ := 1/(8*((L:ℝ)+1))
  have hEta : 0<eta := by dsimp only [eta]; positivity
  obtain ⟨CR,eR,hCR,heR,heR1,hRelative⟩ :=
    exists_actual_same_scaled_correction_relativeGradient_small
      (n:=n+2) (k:=k+1) hΩ hV hVc hVΩ hk
      (by simpa only [Nat.add_assoc] using hm) M D eta hM hD hEta
  obtain ⟨eN,heN,heNR,heN1,hNoncrit⟩ :=
    exists_actual_noncritical_C1_perturbation_radius p hp ell theta C v hv hvp J K hK
  let Csharp := ((L:ℝ)+1)*CR
  have hCsharp : 0<Csharp := mul_pos (by positivity) hCR
  refine ⟨Csharp,min eR eN,hCsharp,lt_min heR heN,
    (min_le_right _ _).trans_lt heNR,(min_le_left _ _).trans heR1,?_⟩
  intro h hh hhe hs U hU r hr hRep
  have hRel := hRelative h hh (hhe.trans (min_le_left _ _)) U hU r hr hRep
  have hJ (y : Space (n+2)) :
      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint‖ ≤ (L:ℝ) := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ (hLip h hh.ne' hs).1
  have hSmall (y : Space (n+2)) (hy : y∈K) :
      ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
          (relativeGradient 0 h r y)‖ ≤ (1/8:ℝ) := by
    have hb := (hRel 0 y (hKV hy)).2
    have hCancel : ((L:ℝ)+1)*eta=(1/8:ℝ) := by dsimp only [eta]; field_simp
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hJ y) hb (norm_nonneg _) L.coe_nonneg)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (L:ℝ) ≤ (L:ℝ)+1) hEta.le).trans_eq hCancel)
  refine ⟨?_,hNoncrit h hh (hhe.trans (min_le_right _ _)) hs r hr hSmall⟩
  intro y hy
  have hb := (hRel 0 y hy).1
  have hPower : 0 ≤ h^(M-((n+2:ℕ):ℝ)/2) := Real.rpow_nonneg hh.le _
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hJ y) hb (norm_nonneg _) L.coe_nonneg)).trans
      ((mul_le_mul_of_nonneg_right
        (by linarith : (L:ℝ) ≤ (L:ℝ)+1) (mul_nonneg hCR.le hPower)).trans_eq (by ring))

end WeightedCalderon.Profile
end
