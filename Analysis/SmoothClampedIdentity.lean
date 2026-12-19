module

public import SourceExtension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A genuinely smooth bounded identity clamp with derivative in [0,1].
A compact smooth cutoff is integrated, rather than multiplied by the
identity. Thus its derivative remains between zero and one. This is the
scalar ingredient for an exact radial noncritical flux extension with
proved global ellipticity; that extension is not asserted by this file.
Author: Codex AI. Reuse: Mathlib FTC and Bochner
bounds, and Alejandro Soto Franco's attributed smooth cutoff via the
separately reviewed SourceExtension theorem, Apache-2.0, immutable commit
216a5e796a8296878a5fe70b9bb4cfa4d0ea6538. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set
open scoped ContDiff

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def clampedPrimitive (χ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  a+∫ t in a..x,χ t

 theorem clampedPrimitive_hasDerivAt (χ : ℝ → ℝ) (hχ : Continuous χ) (a x : ℝ) :
    HasDerivAt (clampedPrimitive χ a) (χ x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (hχ.intervalIntegrable a x)
    hχ.aestronglyMeasurable.stronglyMeasurableAtFilter hχ.continuousAt
  change HasDerivAt (fun y ↦ a+∫ t in a..y,χ t) (χ x) x
  convert! h.const_add a using 1

 theorem clampedPrimitive_contDiff (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a : ℝ) :
    ContDiff ℝ ∞ (clampedPrimitive χ a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x ↦ (clampedPrimitive_hasDerivAt χ hχ.continuous a x).differentiableAt,?_⟩
  have heq : deriv (clampedPrimitive χ a)=χ :=
    funext fun x ↦ (clampedPrimitive_hasDerivAt χ hχ.continuous a x).deriv
  rw [heq]
  exact hχ

 theorem clampedPrimitive_norm_bound (χ : ℝ → ℝ) (hχ : Integrable χ) (a x : ℝ) :
    ‖clampedPrimitive χ a x‖≤‖a‖+∫ t : ℝ,‖χ t‖ := by
  calc
    _≤‖a‖+‖∫ t in a..x,χ t‖ := norm_add_le _ _
    _≤‖a‖+∫ t in uIoc a x,‖χ t‖ := by
      have h : ‖∫ t in a..x,χ t‖≤∫ t in uIoc a x,‖χ t‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      linarith only [h]
    _≤_ := by
      have h := setIntegral_le_integral (s := uIoc a x) hχ.norm (.of_forall fun _ ↦ norm_nonneg _)
      linarith only [h]

 theorem clampedPrimitive_eq_id_on (χ : ℝ → ℝ) (a b : ℝ)
    (hone : EqOn χ (fun _ ↦ 1) (Icc a b)) :
    EqOn (clampedPrimitive χ a) id (Icc a b) := by
  intro x hx
  have heq : (∫ t in a..x,χ t)=∫ t in a..x,(1 : ℝ) :=
    intervalIntegral.integral_congr (by
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      exact hone ⟨ht.1,ht.2.trans hx.2⟩)
  dsimp only [clampedPrimitive,id_eq]
  rw [heq]
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

 theorem clampedPrimitive_constant_left (χ : ℝ → ℝ) (hχ : Continuous χ)
    (a A x : ℝ) (hzero : ∀ t≤A,χ t=0) (hx : x≤A) :
    clampedPrimitive χ a x=clampedPrimitive χ a A := by
  have hz : (∫ t in x..A,χ t)=0 := by
    calc
      _=∫ t in x..A,(0 : ℝ) := intervalIntegral.integral_congr (by
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact hzero t ht.2)
      _=0 := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hχ.intervalIntegrable a x) (hχ.intervalIntegrable x A)
  rw [hz,add_zero] at hadd
  exact congrArg (a+·) hadd

 theorem clampedPrimitive_constant_right (χ : ℝ → ℝ) (hχ : Continuous χ)
    (a B x : ℝ) (hzero : ∀ t,B≤t → χ t=0) (hx : B≤x) :
    clampedPrimitive χ a x=clampedPrimitive χ a B := by
  have hz : (∫ t in B..x,χ t)=0 := by
    calc
      _=∫ t in B..x,(0 : ℝ) := intervalIntegral.integral_congr (by
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact hzero t ht.1)
      _=0 := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hχ.intervalIntegrable a B) (hχ.intervalIntegrable B x)
  rw [hz,add_zero] at hadd
  exact congrArg (a+·) hadd.symm

 theorem exists_smooth_bounded_clamped_identity (a b : ℝ) (hab : a≤b) :
    ∃ (χ ell : ℝ → ℝ) (C : ℝ),0<C ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x,0≤χ x ∧ χ x≤1) ∧
      ContDiff ℝ ∞ ell ∧ (∀ x,HasDerivAt ell (χ x) x) ∧
      EqOn ell id (Icc a b) ∧ (∀ x,‖ell x‖≤C) ∧
      (∀ x,x≤a-1 → ell x=ell (a-1)) ∧
      (∀ x,b+1≤x → ell x=ell (b+1)) := by
  obtain ⟨χ,V,hχ,hχc,hsupp,_,hKV,_,hone,hrange⟩ :=
    exists_cutoff_one_near_compact (Icc a b) (Ioo (a-1) (b+1)) isCompact_Icc isOpen_Ioo
      (by intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let C := ‖a‖+(∫ t : ℝ,‖χ t‖)+1
  have hC : 0<C := by
    have hi : 0≤∫ t : ℝ,‖χ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [C]
    linarith [norm_nonneg a]
  refine ⟨χ,clampedPrimitive χ a,C,hC,hχ,hχc,hrange,
    clampedPrimitive_contDiff χ hχ a,clampedPrimitive_hasDerivAt χ hχ.continuous a,
    clampedPrimitive_eq_id_on χ a b (fun x hx ↦ hone (hKV hx)),?_,?_,?_⟩
  · intro x
    exact (clampedPrimitive_norm_bound χ
      (hχ.continuous.integrable_of_hasCompactSupport hχc) a x).trans
      (by dsimp only [C];linarith)
  · intro x hx
    apply clampedPrimitive_constant_left χ hχ.continuous a (a-1) x ?_ hx
    intro t ht
    exact image_eq_zero_of_notMem_tsupport (fun hs ↦ (not_lt_of_ge ht) (hsupp hs).1)
  · intro x hx
    apply clampedPrimitive_constant_right χ hχ.continuous a (b+1) x ?_ hx
    intro t ht
    exact image_eq_zero_of_notMem_tsupport (fun hs ↦ (not_lt_of_ge ht) (hsupp hs).2)

end WeightedCalderon.Extension
