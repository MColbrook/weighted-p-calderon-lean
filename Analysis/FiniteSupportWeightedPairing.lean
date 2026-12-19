module

public import FiniteSupportL2Pairing
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-! True L2 weighted pairings retain the finite lower-set measure.
Actual L-infinity multiplication and real self-adjoint multiplier
pairing move the bounded coefficient onto the first field. Only its
pointwise bound ON the real support set is needed. No restricted-field
norm or pairing estimate is assumed. Codex AI;
attributed Mathlib/PDEAtlas actual multiplier and finite-set L2 calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem real_L2_weighted_abs_pair_finite_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : Lp ℝ 2 μ) (q : Lp ℝ ∞ μ)
    (E : Set X) (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ᵐ x ∂μ,x ∈ E → ‖f x‖ ≤ C)
    (hq : ∀ᵐ x ∂μ,x ∈ E → ‖q x‖ ≤ D)
    (hg : ∀ᵐ x ∂μ,x ∉ E → g x=0) :
    |⟪f,q • g⟫_ℝ| ≤ C*D*Real.sqrt (μ.real E)*‖g‖ := by
  rw [← Lp.inner_lpSMul_left q]
  apply real_L2_abs_inner_le_finite_support μ _ g E hE hμE (C*D) (mul_nonneg hC hD) _ hg
  filter_upwards [hf,hq,Lp.coeFn_lpSMul (r := (2 : ENNReal)) q f] with x hfX hqX hm
  intro hx
  rw [hm]
  change ‖q x*f x‖ ≤ C*D
  rw [norm_mul]
  exact (mul_le_mul (hqX hx) (hfX hx) (norm_nonneg _) hD).trans_eq (mul_comm D C)

theorem real_L2_weighted_abs_pair_finite_product_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : Lp ℝ 2 μ) (q : Lp ℝ ∞ μ)
    (E : Set X) (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (C D H : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hf : ∀ᵐ x ∂μ,x ∈ E → ‖f x‖ ≤ C)
    (hq : ∀ᵐ x ∂μ,x ∈ E → ‖q x‖ ≤ D)
    (hg : ∀ᵐ x ∂μ,x ∈ E → ‖g x‖ ≤ H)
    (hzero : ∀ᵐ x ∂μ,x ∉ E → q x*f x*g x=0) :
    |⟪f,q • g⟫_ℝ| ≤ C*D*H*μ.real E := by
  have hqf : ∀ᵐ x ∂μ,x ∈ E → ‖(q • f : Lp ℝ 2 μ) x‖ ≤ C*D := by
    filter_upwards [hf,hq,Lp.coeFn_lpSMul (r := (2 : ENNReal)) q f] with x hfX hqX hm
    intro hx
    rw [hm]
    change ‖q x*f x‖ ≤ C*D
    rw [norm_mul]
    exact (mul_le_mul (hqX hx) (hfX hx) (norm_nonneg _) hD).trans_eq (mul_comm D C)
  rw [← Lp.inner_lpSMul_left q]
  apply real_L2_abs_inner_le_finite_product_support μ _ g E hE hμE (C*D) H
    (mul_nonneg hC hD) hH hqf hg
  filter_upwards [hzero,Lp.coeFn_lpSMul (r := (2 : ENNReal)) q f] with x hz hm
  intro hx
  rw [hm]
  exact hz hx

end WeightedCalderon.CriticalRegularity
