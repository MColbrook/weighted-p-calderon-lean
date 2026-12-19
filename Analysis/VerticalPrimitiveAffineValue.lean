module

public import VerticalPrimitiveValueBound

/-! Genuine affine vertical integration. A constant normal slope is subtracted
inside the finite segment integral, so no constant or linear function is
asserted to belong to a global Sobolev space. Codex AI,
reusing the proved pinned ACL primitive and Mathlib's actual integral bounds. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace.Slices
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem abs_lineRepresentative_sub_affine_le_of_derivative_bound
    (u g : ℝ → ℝ) (c M T : ℝ) (hg : Integrable g volume)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hcap : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → |g t-c| ≤ M) :
    |lineRepresentative u g T-lineRepresentative u g 0-c*T| ≤ M*T := by
  have hsub : Integrable (fun t => g t-c) (volume.restrict (Ioc 0 T)) :=
    hg.restrict.sub (integrable_const _)
  have hid : lineRepresentative u g T-lineRepresentative u g 0-c*T =
      ∫ t in Ioc (0 : ℝ) T, (g t-c) := by
    rw [integral_sub hg.restrict (integrable_const _)]
    simp only [lineRepresentative,intervalIntegral.integral_same,
      intervalIntegral.integral_of_le hT]
    simp [hT,mul_comm]
  rw [hid]
  calc
    _ = ‖∫ t in Ioc (0 : ℝ) T, (g t-c)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc (0 : ℝ) T, ‖g t-c‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _t in Ioc (0 : ℝ) T, M := by
      apply integral_mono_ae hsub.norm (integrable_const _)
      filter_upwards [ae_restrict_of_ae hcap,ae_restrict_mem measurableSet_Ioc] with t hc ht
      simpa only [Real.norm_eq_abs] using hc ht
    _ = M*T := by simp [hT,mul_comm]

theorem lineRepresentative_affine_error_of_ae_below_and_derivative_bound
    (u g f : ℝ → ℝ) (c M T : ℝ) (hg : Integrable g volume) (hf : Continuous f)
    (hrep : lineRepresentative u g =ᵐ[volume] u)
    (hbelow : ∀ᵐ t ∂volume, t < 0 → u t = f t)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hcap : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → |g t-c| ≤ M) :
    |lineRepresentative u g T-f 0-c*T| ≤ M*T := by
  rw [←lineRepresentative_anchor_of_ae_below u g f hg hf hrep hbelow]
  exact abs_lineRepresentative_sub_affine_le_of_derivative_bound u g c M T hg hM hT hcap

end WeightedCalderon.CriticalRegularity
