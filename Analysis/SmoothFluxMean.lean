module

public import SmoothFlux
public import ParametricLocal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructed smooth positive mean tensors for the actual nonlinear flux

A genuine global smooth regularization is differentiated and integrated on
the actual line segment. Parameter smoothness, symmetry, positivity and the
exact fundamental-theorem identity are proved. The only segment condition
is a displayed positive distance from zero; no elliptic solver, mean-tensor
identity or positivity conclusion is an input. Author: Codex AI
Codex AI. Reuses the attributed project flux regularization,
Mathlib Bochner FTC/adjoints, and proved parameter differentiation.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false

def fluxSegment (e v : E) (t : ℝ) : E := e + t • (v-e)

def derivativeMean (J : E → E) (e v : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ J (fluxSegment e v t)

theorem derivativeAlong_continuous (J : E → E) (hJ : ContDiff ℝ ∞ J) (e v : E) :
    Continuous (fun t : ℝ ↦ fderiv ℝ J (fluxSegment e v t)) := by
  have hs : ContDiff ℝ ∞ (fluxSegment e v) := by unfold fluxSegment; fun_prop
  exact ((hJ.fderiv_right (m := ∞) (by simp)).comp hs).continuous

theorem derivativeMean_apply (J : E → E) (hJ : ContDiff ℝ ∞ J) (e v w : E) :
    derivativeMean J e v w = ∫ t in (0 : ℝ)..1, fderiv ℝ J (fluxSegment e v t) w := by
  exact ContinuousLinearMap.intervalIntegral_apply ((derivativeAlong_continuous J hJ e v).intervalIntegrable _ _) w

theorem derivativeMean_bilinear (J : E → E) (hJ : ContDiff ℝ ∞ J) (e v z w : E) :
    ⟪z,derivativeMean J e v w⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪z,fderiv ℝ J (fluxSegment e v t) w⟫_ℝ := by
  rw [derivativeMean_apply J hJ]
  exact ((innerSL ℝ z).intervalIntegral_comp_comm
    (((derivativeAlong_continuous J hJ e v).clm_apply continuous_const).intervalIntegrable _ _)).symm

theorem derivativeMean_contDiffOn (U : Set E) (hU : IsOpen U) (J : E → E)
    (hJ : ContDiff ℝ ∞ J) (e : E) (v : E → E) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun x ↦ derivativeMean J e (v x)) U := by
  let H : E × ℝ → E →L[ℝ] E := fun z ↦ fderiv ℝ J (fluxSegment e (v z.1) z.2)
  have hv1 : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ v z.1) (U ×ˢ (univ : Set ℝ)) :=
    hv.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hs : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ fluxSegment e (v z.1) z.2) (U ×ˢ (univ : Set ℝ)) :=
    contDiffOn_const.add (contDiff_snd.contDiffOn.smul (hv1.sub contDiffOn_const))
  have hH : ContDiffOn ℝ ∞ H (U ×ˢ (univ : Set ℝ)) :=
    (hJ.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hs
  exact Parametric.contDiffOn_intervalIntegral U hU H hH 0 1

theorem derivativeMean_segment_identity (J : E → E) (hJ : ContDiff ℝ ∞ J) (e v : E) :
    derivativeMean J e v (v-e) = J v - J e := by
  rw [derivativeMean_apply J hJ]
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ J (fluxSegment e v s))
      (fderiv ℝ J (fluxSegment e v t) (v-e)) t := by
    have hs : HasDerivAt (fluxSegment e v) (v-e) t := by
      change HasDerivAt (fun s : ℝ ↦ e + s • (v-e)) (v-e) t
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (v-e)).const_add e
    exact ((hJ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hs
  have hI : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ J (fluxSegment e v t) (v-e)) volume 0 1 :=
    ((derivativeAlong_continuous J hJ e v).clm_apply continuous_const).intervalIntegrable (0 : ℝ) 1
  have hFTC : (∫ t in (0 : ℝ)..1, fderiv ℝ J (fluxSegment e v t) (v-e)) =
      J (fluxSegment e v 1) - J (fluxSegment e v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hI
  have heq : fluxSegment e v 1 = v := by unfold fluxSegment; simp only [one_smul]; abel
  rw [heq] at hFTC
  simpa only [fluxSegment,zero_smul,add_zero] using hFTC

theorem derivativeMean_symmetric (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (p : ℝ) (e v : E)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ J (fluxSegment e v t) = fluxDerivative p 1 (fluxSegment e v t))
    (z w : E) : ⟪z,derivativeMean J e v w⟫_ℝ = ⟪w,derivativeMean J e v z⟫_ℝ := by
  rw [derivativeMean_bilinear J hJ,derivativeMean_bilinear J hJ]
  apply intervalIntegral.integral_congr
  intro t ht
  change ⟪z,fderiv ℝ J (fluxSegment e v t) w⟫_ℝ = ⟪w,fderiv ℝ J (fluxSegment e v t) z⟫_ℝ
  rw [hD t (by simpa only [uIcc_of_le zero_le_one] using ht)]
  exact fluxDerivative_symmetric p 1 (fluxSegment e v t) z w

theorem derivativeMean_positive (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (p : ℝ) (hp : 1 < p) (e v : E)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ J (fluxSegment e v t) = fluxDerivative p 1 (fluxSegment e v t))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, fluxSegment e v t ≠ 0)
    (z : E) (hz : z ≠ 0) : 0 < ⟪z,derivativeMean J e v z⟫_ℝ := by
  rw [derivativeMean_bilinear J hJ]
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < ⟪z,fderiv ℝ J (fluxSegment e v t) z⟫_ℝ := by
    rw [hD t ht]
    exact fluxDerivative_positive p 1 hp zero_lt_one _ z (hne t ht) hz
  have hc : Continuous (fun t : ℝ ↦ ⟪z,fderiv ℝ J (fluxSegment e v t) z⟫_ℝ) :=
    continuous_const.inner ((derivativeAlong_continuous J hJ e v).clm_apply continuous_const)
  apply intervalIntegral.integral_pos (by norm_num) hc.continuousOn
  · intro t ht
    exact (hpos t (Ioc_subset_Icc_self ht)).le
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,hpos 0 ⟨le_rfl,zero_le_one⟩⟩

set_option maxHeartbeats 1500000 in
theorem exists_smooth_positive_flux_mean (U : Set E) (hU : IsOpen U)
    (p : ℝ) (hp : 1 < p) (δ : ℝ) (hδ : 0 < δ) (e : E)
    (v : E → E) (hv : ContDiffOn ℝ ∞ v U)
    (hsegment : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, δ < ‖fluxSegment e (v x) t‖) :
    ∃ M : E → E →L[ℝ] E, ContDiffOn ℝ ∞ M U ∧
      (∀ x ∈ U, ∀ z w : E, ⟪z,M x w⟫_ℝ = ⟪w,M x z⟫_ℝ) ∧
      (∀ x ∈ U, ∀ z : E, z ≠ 0 → 0 < ⟪z,M x z⟫_ℝ) ∧
      (∀ x ∈ U, M x (v x-e) = flux p 1 (v x) - flux p 1 e) := by
  obtain ⟨J,hJ,hval,hder⟩ := Approximation.exists_smooth_flux_regularization (E := E) p δ hδ
  refine ⟨fun x ↦ derivativeMean J e (v x),derivativeMean_contDiffOn U hU J hJ e v hv,?_,?_,?_⟩
  · intro x hx z w
    exact derivativeMean_symmetric J hJ p e (v x) (fun t ht ↦ hder _ (hsegment x hx t ht)) z w
  · intro x hx z hz
    exact derivativeMean_positive J hJ p hp e (v x)
      (fun t ht ↦ hder _ (hsegment x hx t ht))
      (fun t ht ↦ norm_ne_zero_iff.mp (lt_trans hδ (hsegment x hx t ht)).ne') z hz
  · intro x hx
    rw [derivativeMean_segment_identity J hJ]
    have he : δ ≤ ‖e‖ := by simpa [fluxSegment] using (hsegment x hx 0 ⟨le_rfl,zero_le_one⟩).le
    have hvx : δ ≤ ‖v x‖ := by
      have hh := (hsegment x hx 1 ⟨zero_le_one,le_rfl⟩).le
      have heq : fluxSegment e (v x) 1 = v x := by unfold fluxSegment; simp only [one_smul]; abel
      rwa [heq] at hh
    rw [hval _ hvx,hval _ he]

end WeightedCalderon.ConductivityMetric
