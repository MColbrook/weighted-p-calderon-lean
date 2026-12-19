module
public import ActualFlatScalarCommutatorHolder
import Mathlib.Tactic
/-! Elementary SAME-exponent Holder calculus for the normal Hessian formula.
Finite sums and the reciprocal of a genuinely positive coefficient have
derived constants; no higher scalar-source regularity is needed. Codex AI,
reusing attributed norm-distance Holder and bilinear calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_normal_hessian_holder_finite_sum
    {ι : Type*} [Fintype ι]
    (S : Set E) (f : ι→E→ℝ) (C : ι→ℝ≥0) (γ : ℝ≥0)
    (h : ∀ i,HolderOnWith (C i) γ (f i) S) :
    HolderOnWith (∑ i,C i) γ (fun x => ∑ i,f i x) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  calc
    _ = ‖∑ i,(f i x-f i y)‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i,‖f i x-f i y‖ := norm_sum_le _ _
    _ ≤ ∑ i,(C i : ℝ)*dist x y^(γ : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [dist_eq_norm] using (h i).dist_le hx hy
    _ = ((∑ i,C i : ℝ≥0) : ℝ)*dist x y^(γ : ℝ) := by
      simp only [NNReal.coe_sum,Finset.sum_mul]

theorem actual_normal_hessian_holder_reciprocal
    (S : Set E) (a : E→ℝ) {Ka γ : ℝ≥0}
    (ha : HolderOnWith Ka γ a S) (c : ℝ) (hc : 0<c)
    (hLower : ∀ x∈S,c≤a x) :
    HolderOnWith (Real.toNNReal ((Ka : ℝ)/(c*c))) γ (fun x => (a x)⁻¹) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hax : 0<a x := hc.trans_le (hLower x hx)
  have hay : 0<a y := hc.trans_le (hLower y hy)
  have hid : (a x)⁻¹-(a y)⁻¹=(a y-a x)/(a x*a y) := by
    field_simp [hax.ne',hay.ne']
  have hden : c*c≤‖a x‖*‖a y‖ := by
    rw [Real.norm_of_nonneg hax.le,Real.norm_of_nonneg hay.le]
    exact mul_le_mul (hLower x hx) (hLower y hy) hc.le hax.le
  have hnum : ‖a y-a x‖≤(Ka : ℝ)*dist x y^(γ : ℝ) := by
    have hh := ha.dist_le hy hx
    change ‖a y-a x‖≤(Ka : ℝ)*dist y x^(γ : ℝ) at hh
    rw [dist_comm y x] at hh
    exact hh
  calc
    _ = ‖a y-a x‖/(‖a x‖*‖a y‖) := by rw [hid,norm_div,norm_mul]
    _ ≤ ‖a y-a x‖/(c*c) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc hc) hden
    _ ≤ ((Ka : ℝ)*dist x y^(γ : ℝ))/(c*c) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hc.le hc.le)
    _ = ((Real.toNNReal ((Ka : ℝ)/(c*c)) : ℝ≥0) : ℝ)*dist x y^(γ : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      ring

theorem actual_normal_hessian_holder_add
    (S : Set E) (f g : E→ℝ) {Cf Cg γ : ℝ≥0}
    (hf : HolderOnWith Cf γ f S) (hg : HolderOnWith Cg γ g S) :
    HolderOnWith (Cf+Cg) γ (fun x => f x+g x) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  calc
    _ = ‖(f x-f y)+(g x-g y)‖ := by congr 1; ring
    _ ≤ ‖f x-f y‖+‖g x-g y‖ := norm_add_le _ _
    _ ≤ (Cf : ℝ)*dist x y^(γ : ℝ)+(Cg : ℝ)*dist x y^(γ : ℝ) :=
      add_le_add (by simpa only [dist_eq_norm] using hf.dist_le hx hy)
        (by simpa only [dist_eq_norm] using hg.dist_le hx hy)
    _ = _ := by rw [NNReal.coe_add]; ring
end WeightedCalderon.CriticalRegularity
