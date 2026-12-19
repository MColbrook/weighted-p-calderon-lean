module
public import PhysicalMatrixMetricForcing

/-! Exact scaled complex residual to real L2 bounds. The numerical cancellation
retains M>0 and positive h, and the finite measure factor is explicit.
This is a structural conversion; the actual metric residual and canonical
forcing identification are proved separately and discharge its input.
The first proof adapts the private complex_scaled_component_bounds proof in
OpenAICalderon MeasuredWaveAsymptotic at pinned commit
606ebcb3305a1780744151f8455e6ab81243e8fc, with attribution retained.
New Codex AI actual Lp assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem physical_complex_scaled_component_bounds
    {h C r s : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    (hR : ‖(h : ℂ)^2 * (⟨r,s⟩ : ℂ)‖ ≤ C*h^(M+1)) :
    |r| ≤ C*h^(M-1) ∧ |s| ≤ C*h^(M-1) := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at hR
  have he : h^(M+1)=h^2*h^(M-1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he,mul_left_comm] at hR
  have hB := le_of_mul_le_mul_left hR (pow_pos hh 2)
  exact ⟨(Complex.abs_re_le_norm _).trans hB,(Complex.abs_im_le_norm _).trans hB⟩

theorem physical_L2_bounds_of_scaled_complex_residual
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (F G : Lp ℝ 2 μ) {C : ℝ} (hC : 0 ≤ C) {M : ℕ} (hM : 0 < M)
    {h : ℝ} (hh : 0 < h)
    (hR : ∀ᵐ x ∂μ,‖(h : ℂ)^2 * (⟨F x,G x⟩ : ℂ)‖ ≤ C*h^(M+1)) :
    ‖F‖ ≤ (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)*C*h^(M-1) ∧
      ‖G‖ ≤ (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)*C*h^(M-1) := by
  have hN : 0 ≤ C*h^(M-1) := mul_nonneg hC (pow_nonneg hh.le _)
  constructor
  · have hF : ‖F‖ ≤ (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)*(C*h^(M-1)) := by
      apply Lp.norm_le_of_ae_bound hN
      filter_upwards [hR] with x hx
      simpa only [Real.norm_eq_abs] using (physical_complex_scaled_component_bounds hh hM hx).1
    simpa only [mul_assoc] using hF
  · have hG : ‖G‖ ≤ (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)*(C*h^(M-1)) := by
      apply Lp.norm_le_of_ae_bound hN
      filter_upwards [hR] with x hx
      simpa only [Real.norm_eq_abs] using (physical_complex_scaled_component_bounds hh hM hx).2
    simpa only [mul_assoc] using hG

end WeightedCalderon.GreenSource
