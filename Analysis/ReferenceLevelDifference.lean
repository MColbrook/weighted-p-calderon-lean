module

public import SmoothReferencePositionPrimitive

/-! Actual fixed-level primitive differences and their true tail factors.
The difference of the two interval primitives is the genuine integral
from k to the clamped state, for BOTH endpoint orders. True pointwise
flux/position-row caps give a bound proportional to (k-N)+, so the value
vanishes on the actual upper set rather than leaving a constant error.
No numerical derivative cap is fabricated: each displayed cap is explicit
and must be discharged from the constitutive/geometry estimates.
These are real calculus values; native and boundary trace transport are
separate. Reuse pinned interval FTC/additivity and Bochner bounds.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

theorem normalReferencePrimitive_level_difference {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) (y : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    normalReferencePrimitive G (y,b)-normalReferencePrimitive G (y,a)=
      ∫ t in a..b,G (y,t) := by
  have hc : Continuous (fun t : ℝ => G (y,t)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) a) (hc.intervalIntegrable a b)
  change (∫ t in (0 : ℝ)..b,G (y,t))-(∫ t in (0 : ℝ)..a,G (y,t))=_
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact hh.symm

theorem normalReferencePositionPrimitive_level_difference {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (y v : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    normalReferencePositionPrimitive G v (y,b)-normalReferencePositionPrimitive G v (y,a)=
      ∫ t in a..b,fderiv ℝ G (y,t) (v,0) := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ G (y,t) (v,0)) :=
    ((hG.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) a) (hc.intervalIntegrable a b)
  simp only [normalReferencePositionPrimitive,
    fderiv_normalReferencePrimitive_position G (hG.of_le (by simp))]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact hh.symm

private theorem clamped_interval_norm_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ→E) (N k C : ℝ)
    (hbound : ∀ t∈Set.uIcc (min N k) k,‖f t‖≤C) :
    ‖∫ t in k..min N k,f t‖≤C*max (k-N) 0 := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := k) (b := min N k) (C := C) (f := f) (fun t ht => hbound t (by
      have hh : t∈Set.uIcc k (min N k) := ⟨ht.1.le,ht.2⟩
      rwa [Set.uIcc_comm] at hh))
  have hd : |min N k-k|=max (k-N) 0 := by
    by_cases h : N≤k
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
        max_eq_left (sub_nonneg.mpr h)]
    · have hh : k≤N := (lt_of_not_ge h).le
      rw [min_eq_right hh,sub_self,abs_zero,max_eq_right (sub_nonpos.mpr hh)]
  simpa only [hd] using hh

theorem normalReferencePrimitive_lower_difference_norm_bound {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) (y : EuclideanSpace ℝ (Fin n)) (N k C : ℝ)
    (hbound : ∀ t∈Set.uIcc (min N k) k,‖G (y,t)‖≤C) :
    ‖normalReferencePrimitive G (y,min N k)-normalReferencePrimitive G (y,k)‖≤
      C*max (k-N) 0 := by
  rw [normalReferencePrimitive_level_difference G hG]
  exact clamped_interval_norm_bound (fun t => G (y,t)) N k C hbound

theorem normalReferencePositionPrimitive_lower_difference_norm_bound {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (y v : EuclideanSpace ℝ (Fin n)) (N k C : ℝ)
    (hbound : ∀ t∈Set.uIcc (min N k) k,‖fderiv ℝ G (y,t) (v,0)‖≤C) :
    ‖normalReferencePositionPrimitive G v (y,min N k)-
        normalReferencePositionPrimitive G v (y,k)‖≤C*max (k-N) 0 := by
  rw [normalReferencePositionPrimitive_level_difference G hG]
  exact clamped_interval_norm_bound (fun t => fderiv ℝ G (y,t) (v,0)) N k C hbound

end WeightedCalderon.CriticalRegularity
