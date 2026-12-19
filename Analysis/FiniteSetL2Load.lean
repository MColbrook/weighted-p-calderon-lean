module
public import NativeSuperlevelLoad

/-! True L2 load bounds supported on a finite-measure set in ANY measure space.
The ambient measure is not assumed finite. Only the displayed support set
has finite measure, as required for actual halfspace cutoff localization.
The proof reuses the actual integral norm identity and adapts the checked
finite-ambient-measure indicator proof of L2_restricted_load_norm_sq_le
(Codex AI) using Mathlib integrability on the finite
set. No supplied load-norm estimate or native execution is used.
New proof: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

 theorem L2_supported_norm_sq_le_of_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 2 μ) (E : Set X) (hE : MeasurableSet E)
    (hμE : μ E ≠ ∞) (M : ℝ) (hM : 0 ≤ M)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (hs : (g : X → ℝ) =ᵐ[μ] E.indicator g) :
    ‖g‖^2 ≤ M^2*μ.real E := by
  classical
  have hgi : Integrable (fun x => ‖g x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp g).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hei : Integrable (E.indicator (fun _ : X => M^2)) μ :=
    (integrable_indicator_iff hE).2 (integrableOn_const hμE)
  have hle : (fun x => ‖g x‖^2) ≤ᵐ[μ] E.indicator (fun _ : X => M^2) := by
    filter_upwards [hg,hs] with x hgx hsx
    by_cases hx : x ∈ E
    · simp only [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) hgx 2
    · simp only [hsx,indicator_of_notMem hx,norm_zero,zero_pow (by norm_num : 2 ≠ 0),le_refl]
  rw [CriticalRegularity.real_L2_norm_sq_integral μ g]
  calc
    _ ≤ ∫ x, E.indicator (fun _ : X => M^2) x ∂μ := integral_mono_ae hgi hei hle
    _ = _ := by rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]

end WeightedCalderon.Extension
