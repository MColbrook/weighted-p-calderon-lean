module

public import SmoothClampedIdentity
public import FluxDerivative

/-! A true smooth radial p-flux modification agreeing on an annulus.
The integrated bounded identity clamp is applied to log(norm squared).
It is constant near the origin and infinity. Smoothness at zero and the
actual band agreement are proved; no global monotonicity is asserted here.
Author: Codex AI. Reuse: Mathlib smooth/log/real-power
calculus and the attributed true p-flux derivative; the primitive clamp is
constructed in SmoothClampedIdentity using the pinned smooth cutoff. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def clampedLogNormSq (ell : ℝ → ℝ) (A : ℝ) (a : E) : ℝ := by
  classical
  exact if a=0 then ell A else ell (Real.log (‖a‖^2))

 def clampedRadialWeight (p : ℝ) (ell : ℝ → ℝ) (A : ℝ) (a : E) : ℝ :=
  Real.exp (((p-2)/2)*clampedLogNormSq ell A a)

 def clampedRadialFlux (p : ℝ) (ell : ℝ → ℝ) (A : ℝ) (a : E) : E :=
  clampedRadialWeight p ell A a • a

 theorem clampedLogNormSq_eq_const_near_zero (ell : ℝ → ℝ) (A : ℝ)
    (hleft : ∀ x,x≤A → ell x=ell A) :
    clampedLogNormSq (E := E) ell A =ᶠ[𝓝 0] fun _ ↦ ell A := by
  have hr : 0< min 1 (Real.exp A) := lt_min (by norm_num) (Real.exp_pos A)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with y hy
  have hn : ‖y‖< min 1 (Real.exp A) := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  by_cases hy0 : y=0
  · simp only [clampedLogNormSq,hy0,ite_true]
  · have hs : ‖y‖^2<Real.exp A := by
      have h1 := (lt_min_iff.mp hn).1
      have h2 := (lt_min_iff.mp hn).2
      nlinarith only [h1,h2,norm_nonneg y]
    have hp : 0<‖y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
    have hlog : Real.log (‖y‖^2)≤A := ((Real.log_lt_iff_lt_exp hp).mpr hs).le
    simp only [clampedLogNormSq,ite_eq_right hy0,hleft _ hlog]

 theorem clampedLogNormSq_contDiff (ell : ℝ → ℝ) (hell : ContDiff ℝ ∞ ell)
    (A : ℝ) (hleft : ∀ x,x≤A → ell x=ell A) :
    ContDiff ℝ ∞ (clampedLogNormSq (E := E) ell A) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : a=0
  · subst a
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E ↦ ell A) 0).congr_of_eventuallyEq
      (clampedLogNormSq_eq_const_near_zero ell A hleft)
  · have heq : clampedLogNormSq ell A =ᶠ[𝓝 a] fun y : E ↦ ell (Real.log (‖y‖^2)) := by
      filter_upwards [(isClosed_singleton.isOpen_compl : IsOpen ({0} : Set E)ᶜ).mem_nhds ha]
        with y hy
      have hy0 : y≠0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hy
      simp only [clampedLogNormSq,ite_eq_right hy0]
    have hs : ‖a‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    exact (hell.contDiffAt.comp a ((contDiff_norm_sq ℝ).contDiffAt.log hs)).congr_of_eventuallyEq heq

 theorem clampedRadialFlux_contDiff (p : ℝ) (ell : ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (A : ℝ) (hleft : ∀ x,x≤A → ell x=ell A) :
    ContDiff ℝ ∞ (clampedRadialFlux (E := E) p ell A) :=
  ((contDiff_const.mul (clampedLogNormSq_contDiff ell hell A hleft)).exp).smul contDiff_id

 theorem clampedRadialFlux_eq_flux (p : ℝ) (ell : ℝ → ℝ) (A a b : ℝ)
    (hid : EqOn ell id (Icc a b)) (z : E) (hz : z≠0)
    (hband : Real.log (‖z‖^2)∈Icc a b) :
    clampedRadialFlux p ell A z=flux p 1 z := by
  have hw : clampedRadialWeight p ell A z=‖z‖^(p-2) := by
    dsimp only [clampedRadialWeight,clampedLogNormSq]
    rw [ite_eq_right hz,hid hband]
    dsimp only [id_eq]
    rw [Real.log_pow,Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
    congr 1
    ring
  simp only [clampedRadialFlux,hw,flux,one_mul]

 theorem clampedRadialWeight_bounds (p : ℝ) (ell : ℝ → ℝ) (A C : ℝ)
    (hell : ∀ x,‖ell x‖≤C) (z : E) :
    Real.exp (-|(p-2)/2| * C)≤clampedRadialWeight p ell A z ∧
      clampedRadialWeight p ell A z≤Real.exp (|(p-2)/2| * C) := by
  have hL : |clampedLogNormSq ell A z|≤C := by
    dsimp only [clampedLogNormSq]
    split <;> simpa only [Real.norm_eq_abs] using hell _
  have h := mul_le_mul_of_nonneg_left hL (abs_nonneg ((p-2)/2))
  rw [← abs_mul] at h
  have hb := abs_le.mp h
  constructor
  · apply Real.exp_le_exp.mpr
    linarith only [hb.1]
  · exact Real.exp_le_exp.mpr hb.2

end WeightedCalderon.Extension
