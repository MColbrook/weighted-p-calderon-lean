module
public import CorrectedJacobianFamily
public import InverseParametricComposition
/-! Actual smooth periodic Jacobian primitives on a fixed compact target.
The true inverse is localized by the existing proved inverse-family factory.
The returned CLM-valued family agrees with the SAME actual pulled Jacobian;
no matrix-family or derivative-bound certificate is an input. Codex AI,
reusing the attributed corrected map, inverse and periodic family proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_pulledJacobian_smooth_periodic_family
    (n : ℕ) (p : ℝ) (hp : 1<p)
    (ell theta : EuclideanSpace ℝ (Fin (n+2))×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (K : Set (EuclideanSpace ℝ (Fin (n+2)))) (hK : IsCompact K) :
    ∃ (G : (EuclideanSpace ℝ (Fin (n+2))×ℝ)×ℝ→
          EuclideanSpace ℝ (Fin (n+2))→L[ℝ]EuclideanSpace ℝ (Fin (n+2))) (ε : ℝ),
      ContDiff ℝ ∞ G ∧ IsFastPeriodicFamily (flattenFastPeriod p) G ∧
      0<ε ∧ ε<C.radius ∧ ε≤1 ∧
      ∀ h : ℝ,∀ hh : 0<h,h≤ε → ∀ hsmall : |h|<C.radius,∀ y∈K,
        G ((y,y 1/h),h)=fderiv ℝ (correctedFlatten n p hp h ell theta)
          (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y) := by
  let δ : ℝ := min 1 (C.radius/2)
  have hδ : 0<δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ<C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R,V,hR,hRp,hV,hKV,hVU,hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let S : ((EuclideanSpace ℝ (Fin (n+2))×ℝ)×ℝ)→
      ((EuclideanSpace ℝ (Fin (n+2))×ℝ)×ℝ) := fun z =>
    ((euclideanAverageInverseCLM n p z.1.1+z.2 • R z,flattenInverse p z.1.2),z.2)
  let G := (correctedJacobianFamily n p hp ell theta) ∘ S
  have hSlow : ContDiff ℝ ∞
      (fun z : (EuclideanSpace ℝ (Fin (n+2))×ℝ)×ℝ =>
        euclideanAverageInverseCLM n p z.1.1+z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add
      (contDiff_snd.smul hR)
  have hS : ContDiff ℝ ∞ S :=
    (hSlow.prodMk ((flattenInverse_contDiff p).comp contDiff_fst.snd)).prodMk contDiff_snd
  have hG : ContDiff ℝ ∞ G :=
    (correctedJacobianFamily_contDiff n p hp ell theta C.ell_smooth C.theta_smooth).comp hS
  have hGp : IsFastPeriodicFamily (flattenFastPeriod p) G := by
    intro h y s
    have hRValue : R ((y,s+flattenFastPeriod p),h)=R ((y,s),h) := hRp h y s
    change correctedJacobianFamily n p hp ell theta
      ((euclideanAverageInverseCLM n p y+h • R ((y,s+flattenFastPeriod p),h),
        flattenInverse p (s+flattenFastPeriod p)),h)=_
    rw [hRValue,flattenInverse_period_shift p hp]
    exact correctedJacobianFamily_periodic n p hp ell theta h
      (euclideanAverageInverseCLM n p y+h • R ((y,s),h)) (flattenInverse p s)
  refine ⟨G,δ,hG,hGp,hδ,hδR,min_le_left _ _,?_⟩
  intro h hh hhδ hsmall y hy
  have hyV : (y,h)∈V := hKV ⟨hy,abs_le.mp (by rw [abs_of_pos hh];exact hhδ)⟩
  have hinv := correctedFlattenInverse_decomposition n p hp ell theta C h hh.ne' hsmall y
  rw [←hReq (y,h) hyV (y 1/h)] at hinv
  change correctedJacobianFamily n p hp ell theta
    ((euclideanAverageInverseCLM n p y+h • R ((y,y 1/h),h),flattenInverse p (y 1/h)),h)=_
  rw [←hinv]
  exact (pulledJacobian_eq_family n p hp ell theta C h hh.ne' hsmall y).symm

end WeightedCalderon.Profile
end
