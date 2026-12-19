module
public import OuterWeightSobolevMultiplier
public import InverseParametricComposition
/-! Actual smooth periodic scalar primitive exp(c composed with X_h)/det DF_h.
The inverse-coordinate and reciprocal-denominator families are CONSTRUCTED
from the original slow-coordinate control. This retains their smooth family
before Sobolev graph assembly. Codex AI, directly reusing the attributed
OuterWeightSobolevMultiplier and genuine inverse localization arguments. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_outerWeight_smooth_periodic_family
    (n : ℕ) (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n+2))) (hK : IsCompact K) :
    ∃ (G : (Space (n+2)×ℝ)×ℝ→ℝ) (ε : ℝ),
      ContDiff ℝ ∞ G ∧ IsFastPeriodicFamily (flattenFastPeriod p) G ∧
      0<ε ∧ ε<C.radius ∧ ε≤1 ∧
      ∀ h : ℝ,∀ hh : 0<h,h≤ε → ∀ hsmall : |h|<C.radius,∀ y∈K,
        G ((y,y 1/h),h)=
          Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))/
            (fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).det := by
  let δ : ℝ := min 1 (C.radius/2)
  have hδ : 0<δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ<C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R,V,hR,hRp,hV,hKV,hVU,hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  obtain ⟨H,η,hη,hηR,hη1,hH,hHp,hHValue⟩ :=
    exists_smooth_residualDenominator_family p hp ell theta C
  let A : (Space (n+2)×ℝ)×ℝ→ℝ := fun z =>
    Real.exp (c z.1.1)*kappa p*phaseRadius p hp z.1.2^(p-1)*H z
  have hRad : ContDiff ℝ ∞
      (fun z : (Space (n+2)×ℝ)×ℝ => phaseRadius p hp z.1.2^(p-1)) :=
    ((phaseRadius_contDiff p hp).comp contDiff_fst.snd).rpow_const_of_ne
      (fun z => (phaseRadius_pos p hp _).ne')
  have hA : ContDiff ℝ ∞ A :=
    ((((hc.comp contDiff_fst.fst).exp).mul contDiff_const).mul hRad).mul hH
  have hAp : IsFastPeriodicFamily (profilePeriod p) A := by
    intro h y s
    have hHper : H ((y,s+profilePeriod p),h)=H ((y,s),h) := hHp h y s
    change Real.exp (c y)*kappa p*phaseRadius p hp (s+profilePeriod p)^(p-1)*
      H ((y,s+profilePeriod p),h)=_
    rw [phaseRadius_periodic p hp s,hHper]
  let G := inverseComposedParametricFamily n p R A
  have hG : ContDiff ℝ ∞ G := inverseComposedParametricFamily_contDiff n p R A hR hA
  have hGp : IsFastPeriodicFamily (flattenFastPeriod p) G :=
    inverseComposedParametricFamily_periodic n p hp R A hRp hAp
  let ε := min δ η
  refine ⟨G,ε,hG,hGp,lt_min hδ hη,(min_le_left _ _).trans_lt hδR,
    (min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro h hh hhε hsmall y hy
  have hhδ : h≤δ := hhε.trans (min_le_left _ _)
  have hhη : h≤η := hhε.trans (min_le_right _ _)
  have hyV : (y,h)∈V := hKV ⟨hy,abs_le.mp (by rw [abs_of_pos hh];exact hhδ)⟩
  have hinv := correctedFlattenInverse_decomposition n p hp ell theta C h hh.ne' hsmall y
  rw [←hReq (y,h) hyV (y 1/h)] at hinv
  change A ((euclideanAverageInverseCLM n p y+h • R ((y,y 1/h),h),
    flattenInverse p (y 1/h)),h)=_
  rw [←hinv]
  dsimp only [A]
  rw [hHValue h hh hhη hsmall y]
  have hκ : kappa p≠0 := (kappa_pos p hp).ne'
  have hRpow : phaseRadius p hp (flattenInverse p (y 1/h))^(p-1)≠0 :=
    (Real.rpow_pos_of_pos (phaseRadius_pos p hp _) _).ne'
  have hDet : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).det≠0 :=
    (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall _).ne'
  field_simp [hκ,hRpow,hDet]
  <;> ring

end WeightedCalderon.Profile
end
