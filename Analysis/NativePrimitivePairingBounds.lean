module

public import NativeLowerPairingSupport

/-!
# True lower-measure bounds for nested primitive/tail products

Actual infinity multiplication preserves the true lower-tail support.
The measure-localized L2 pairing bound and the genuine Lp multiplication
norms retain every coefficient norm and the square-root measure factor.
No integral bound is assumed. These numerical adapters are independent
of any ellipticity or derivative-tensor upper bound.
Assembly: Codex AI; reused pinned Lp bounds and
actual lower-set restrictions are attributed in their source modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_abs_inner_lower_tail_two_products_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f : DerivLp n 2 Ω) (a b : DerivLp n ∞ Ω)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C) :
    |⟪f,a • (b • wkpBaseCoordinateCLM (nativeLowerTruncation u κ))⟫_ℝ| ≤
      C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)*
        (‖a‖*(‖b‖*‖wkpBaseCoordinateCLM (nativeLowerTruncation u κ)‖)) := by
  have hs0 := native_lower_tail_base_support u κ
  have hs1 := native_lpSMul_lower_support u κ b _ hs0
  have hs := native_lpSMul_lower_support u κ a _ hs1
  have he := native_abs_inner_lower_measure_bound u κ f _ C hC hf hs
  have hn := (Lp.norm_smul_le (r := (2 : ENNReal)) a (b • wkpBaseCoordinateCLM (nativeLowerTruncation u κ))).trans
    (mul_le_mul_of_nonneg_left (Lp.norm_smul_le (r := (2 : ENNReal)) b (wkpBaseCoordinateCLM (nativeLowerTruncation u κ))) (norm_nonneg _))
  exact he.trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem native_abs_inner_lower_tail_three_products_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f : DerivLp n 2 Ω) (a b c : DerivLp n ∞ Ω)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C) :
    |⟪f,a • (b • (c • wkpBaseCoordinateCLM (nativeLowerTruncation u κ)))⟫_ℝ| ≤
      C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)*
        (‖a‖*(‖b‖*(‖c‖*‖wkpBaseCoordinateCLM (nativeLowerTruncation u κ)‖))) := by
  have hs0 := native_lower_tail_base_support u κ
  have hs1 := native_lpSMul_lower_support u κ c _ hs0
  have hs2 := native_lpSMul_lower_support u κ b _ hs1
  have hs := native_lpSMul_lower_support u κ a _ hs2
  have he := native_abs_inner_lower_measure_bound u κ f _ C hC hf hs
  have hnC := Lp.norm_smul_le (r := (2 : ENNReal)) c (wkpBaseCoordinateCLM (nativeLowerTruncation u κ))
  have hnB := (Lp.norm_smul_le (r := (2 : ENNReal)) b (c • wkpBaseCoordinateCLM (nativeLowerTruncation u κ))).trans
    (mul_le_mul_of_nonneg_left hnC (norm_nonneg _))
  have hnA := (Lp.norm_smul_le (r := (2 : ENNReal)) a (b • (c • wkpBaseCoordinateCLM (nativeLowerTruncation u κ)))).trans
    (mul_le_mul_of_nonneg_left hnB (norm_nonneg _))
  exact he.trans (mul_le_mul_of_nonneg_left hnA (by positivity))


end WeightedCalderon.CriticalRegularity
