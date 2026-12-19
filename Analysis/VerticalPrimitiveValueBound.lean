module
public import PDE.Spaces.Sobolev.Calculus.Slicing.LineRepresentative
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Actual one-dimensional Sobolev primitives anchored by genuine below-plane
data, then bounded by the actual normal weak derivative. No continuous unknown
or boundary-value certificate is supplied: equality below the plane plus the
proved ACL representative yields its true boundary anchor.
Reuse: PDEAtlas Team Apache-2.0 normalized primitive and proved absolute
continuity at pinned 5667695a5658fd715b2b0066e961f33fe056b258; Mathlib
positive-open-measure equality and actual integral norm/order.
New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace.Slices
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem lineRepresentative_anchor_of_ae_below
    (u g f : ℝ → ℝ) (hg : Integrable g volume) (hf : Continuous f)
    (hrep : lineRepresentative u g =ᵐ[volume] u)
    (hbelow : ∀ᵐ t ∂volume,t<0 → u t=f t) :
    lineRepresentative u g 0=f 0 := by
  have hc : ContinuousOn (lineRepresentative u g) (Icc (-1 : ℝ) 0) := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ)≤0)] using
      (absolutelyContinuousOnInterval_lineRepresentative (u := u) hg (-1) 0).continuousOn
  have heq : lineRepresentative u g =ᵐ[volume.restrict (Icc (-1 : ℝ) 0)] f := by
    filter_upwards [ae_restrict_of_ae hrep,ae_restrict_of_ae hbelow,
      ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t hr hb ht hn
    exact hr.trans (hb (lt_of_le_of_ne ht.2 hn))
  exact (Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ)≠0)
    heq hc hf.continuousOn) (by constructor <;> norm_num)

theorem abs_lineRepresentative_sub_zero_le_of_derivative_bound
    (u g : ℝ → ℝ) (M T : ℝ) (hg : Integrable g volume)
    (hM : 0≤M) (hT : 0≤T)
    (hcap : ∀ᵐ t ∂volume,t∈Ioc 0 T → |g t|≤M) :
    |lineRepresentative u g T-lineRepresentative u g 0|≤M*T := by
  have hid : lineRepresentative u g T-lineRepresentative u g 0=
      ∫ t in (0 : ℝ)..T,g t := by
    simp only [lineRepresentative,intervalIntegral.integral_same]
    ring
  rw [hid,intervalIntegral.integral_of_le hT]
  calc
    _ = ‖∫ t in Ioc (0 : ℝ) T,g t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc (0 : ℝ) T,‖g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _t in Ioc (0 : ℝ) T,M := by
      apply integral_mono_ae hg.norm.restrict (integrable_const _)
      filter_upwards [ae_restrict_of_ae hcap,ae_restrict_mem measurableSet_Ioc] with t hc ht
      simpa only [Real.norm_eq_abs] using hc ht
    _ = M*T := by simp [hT,mul_comm]

theorem lineRepresentative_value_error_of_ae_below_and_derivative_bound
    (u g f : ℝ → ℝ) (M T : ℝ) (hg : Integrable g volume) (hf : Continuous f)
    (hrep : lineRepresentative u g =ᵐ[volume] u)
    (hbelow : ∀ᵐ t ∂volume,t<0 → u t=f t)
    (hM : 0≤M) (hT : 0≤T)
    (hcap : ∀ᵐ t ∂volume,t∈Ioc 0 T → |g t|≤M) :
    |lineRepresentative u g T-f 0|≤M*T := by
  rw [←lineRepresentative_anchor_of_ae_below u g f hg hf hrep hbelow]
  exact abs_lineRepresentative_sub_zero_le_of_derivative_bound u g M T hg hM hT hcap

end WeightedCalderon.CriticalRegularity
