module
public import FullPaperMatrixSourceBridge
public import WeightedGradientSpace
/-! The literal weighted-norm finite energy and actual tensor-quadratic
finite energy are equivalent. True critical-zero fields handle every point
where the totalized tensor formula is singular. Codex AI;
the already proved actual derivative bounds and square-root identity are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory
open scoped InnerProductSpace ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem weighted_energy_integrable_iff_tensor
    {n : ℕ} (μ : Measure (Space n)) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hhm : AEStronglyMeasurable h μ)
    (hγnonneg : ∀ᵐ x ∂μ,0 ≤ γ x)
    (hcrit : ∀ᵐ x ∂μ,a x=0 → h x=0) :
    Integrable (fun x => γ x * ‖a x‖^(p-2) * ‖h x‖^2) μ ↔
      Integrable (fun x => ⟪h x,fluxDerivative p (γ x) (a x) (h x)⟫_ℝ) μ := by
  let w : Space n → ℝ := fun x => γ x * ‖a x‖^(p-2) * ‖h x‖^2
  let q : Space n → ℝ := fun x => ⟪h x,fluxDerivative p (γ x) (a x) (h x)⟫_ℝ
  have hc : 0  <  min (1 : ℝ) (p-1) := lt_min (by norm_num) (sub_pos.mpr hp)
  have hwm : AEStronglyMeasurable w μ := by
    have hm := (hγm.mul (ham.norm.aemeasurable.pow_const (p-2)).aestronglyMeasurable).mul
      (hhm.norm.mul hhm.norm)
    apply hm.congr
    exact Filter.Eventually.of_forall (fun x => by
      simp only [w,pow_two,Pi.mul_apply])
  have hS := tensorSqrt_aestronglyMeasurable p γ a h hγm ham hhm
  have hqm : AEStronglyMeasurable q μ :=
    (hS.inner hS).congr (hγnonneg.mono (fun x hγx => by
      simpa only [q,fluxDerivative_eq_source] using
        tensorSqrt_inner p (γ x) hp hγx (a x) (h x) (h x)))
  have hBounds : ∀ᵐ x ∂μ,
      min (1 : ℝ) (p-1)*w x ≤ q x ∧ q x ≤ max (1 : ℝ) (p-1)*w x := by
    filter_upwards [hγnonneg,hcrit] with x hγx hcx
    by_cases hax : a x=0
    · have hhx := hcx hax
      simp [w,q,hhx,fluxDerivative]
    · simpa only [w,q,fluxDerivative_eq_source,mul_assoc,mul_left_comm,mul_comm] using
        WeightedCalderon.fluxDerivative_bounds p (γ x) hγx (a x) (h x) hax
  have hw0 : ∀ᵐ x ∂μ,0 ≤ w x := hγnonneg.mono (fun x hx =>
    mul_nonneg (mul_nonneg hx (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
  constructor
  · intro hw
    apply (hw.const_mul (max (1 : ℝ) (p-1))).mono' hqm
    filter_upwards [hBounds,hw0] with x hb hwx
    have hqx : 0 ≤ q x := (mul_nonneg hc.le hwx).trans hb.1
    simpa only [Real.norm_eq_abs,abs_of_nonneg hqx] using hb.2
  · intro hq
    apply (hq.const_mul ((min (1 : ℝ) (p-1))⁻¹)).mono' hwm
    filter_upwards [hBounds,hw0] with x hb hwx
    rw [Real.norm_eq_abs,abs_of_nonneg hwx]
    simpa only [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using
      mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hc.le)

end PalomarPaper
end
