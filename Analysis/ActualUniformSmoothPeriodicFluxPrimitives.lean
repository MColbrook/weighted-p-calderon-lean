module
public import ActualPulledJacobianSmoothPeriodicFamily
public import ActualOuterWeightSmoothPeriodicFamily
public import ActualPeriodicCompactParameterBounds
public import ActualBackgroundGradientFamily
/-! Uniform genuine primitives for the original transformed nonlinear flux.
All smooth periodic families, the small parameter range, reference floor
and common finite cap are CONSTRUCTED from the original correctors and
coordinate control. No coefficient-family or uniform-bound certificate
is an input. Codex AI; attributed actual inverse/background reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space (n+2)
local notation "P" => (E×ℝ)×ℝ

theorem exists_actual_uniform_smooth_periodic_flux_primitives
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→E×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : E→ℝ) (hc : ContDiff ℝ ∞ c) (K : Set E) (hK : IsCompact K) :
    ∃ (W : P→ℝ) (J : P→E→L[ℝ]E) (Q : P→E) (ε B : ℝ),
      ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ Q ∧
      IsFastPeriodicFamily (flattenFastPeriod p) W ∧
      IsFastPeriodicFamily (flattenFastPeriod p) J ∧
      IsFastPeriodicFamily (flattenFastPeriod p) Q ∧
      0<ε ∧ ε<C.radius ∧ ε≤1 ∧ 1≤B ∧
      (∀ h : ℝ,|h|≤ε → ∀ y∈K,∀ s : ℝ,
        |W ((y,s),h)|≤B ∧ ‖J ((y,s),h)‖≤B ∧ ‖Q ((y,s),h)‖≤B ∧
          (1/4:ℝ)≤‖Q ((y,s),h)‖) ∧
      ∀ h : ℝ,∀ hh : 0<h,h≤ε → ∀ hsmall : |h|<C.radius,∀ y∈K,
        W ((y,y 1/h),h)=
            Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))/
              (fderiv ℝ (correctedFlatten n p hp h ell theta)
                (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).det ∧
        J ((y,y 1/h),h)=fderiv ℝ (correctedFlatten n p hp h ell theta)
          (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y) ∧
        Q ((y,y 1/h),h)=actualTransformedBackgroundGradient p hp ell theta C v M
          h hh.ne' hsmall y := by
  obtain ⟨W,εW,hW,hWp,hεW,hεWR,hεW1,hWValue⟩ :=
    exists_actual_outerWeight_smooth_periodic_family n p hp ell theta C c hc K hK
  obtain ⟨J,εJ,hJ,hJp,hεJ,hεJR,hεJ1,hJValue⟩ :=
    exists_actual_pulledJacobian_smooth_periodic_family n p hp ell theta C K hK
  obtain ⟨Q,εQ,hQ,hQp,hεQ,hεQR,hεQ1,hQZero,hQLower,hQValue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M K hK
  obtain ⟨BW,hBW,hWB⟩ := PeriodicBounds.exists_actual_uniform_fast_phase_bound_on_compact_strip
    K hK (flattenFastPeriod p) (flattenFastPeriod_pos p hp) 1 W hW.continuous hWp
  obtain ⟨BJ,hBJ,hJB⟩ := PeriodicBounds.exists_actual_uniform_fast_phase_bound_on_compact_strip
    K hK (flattenFastPeriod p) (flattenFastPeriod_pos p hp) 1 J hJ.continuous hJp
  obtain ⟨BQ,hBQ,hQB⟩ := PeriodicBounds.exists_actual_uniform_fast_phase_bound_on_compact_strip
    K hK (flattenFastPeriod p) (flattenFastPeriod_pos p hp) 1 Q hQ.continuous hQp
  let ε := min εQ (min εJ εW)
  let B := 1+BW+BJ+BQ
  have hε : 0<ε := lt_min hεQ (lt_min hεJ hεW)
  have hεQle : ε≤εQ := min_le_left _ _
  have hεJle : ε≤εJ := (min_le_right _ _).trans (min_le_left _ _)
  have hεWle : ε≤εW := (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε≤1 := hεQle.trans hεQ1
  have hB : 1≤B := by dsimp [B];linarith
  have hBWle : BW≤B := by dsimp [B];linarith
  have hBJle : BJ≤B := by dsimp [B];linarith
  have hBQle : BQ≤B := by dsimp [B];linarith
  refine ⟨W,J,Q,ε,B,hW,hJ,hQ,hWp,hJp,hQp,hε,hεQle.trans_lt hεQR,hε1,hB,?_,?_⟩
  · intro h hh y hy s
    have hh1 : |h|≤1 := hh.trans hε1
    refine ⟨?_,(hJB h hh1 y hy s).trans hBJle,(hQB h hh1 y hy s).trans hBQle,
      (hQLower h (hh.trans hεQle) y hy s).le⟩
    simpa only [Real.norm_eq_abs] using (hWB h hh1 y hy s).trans hBWle
  · intro h hh hhε hsmall y hy
    exact ⟨hWValue h hh (hhε.trans hεWle) hsmall y hy,
      hJValue h hh (hhε.trans hεJle) hsmall y hy,
      hQValue h hh (hhε.trans hεQle) hsmall y hy⟩

end WeightedCalderon.Profile
end
