module

public import NativeLowerPairingBound
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-!
# Actual lower-tail supports and measure-localized cutoff pairings

The genuine truncated value and every weak derivative vanish outside
the actual lower set. Actual infinity multiplication preserves that
support. The previously constructed lower-set L2 restriction therefore
bounds primitive/tail pairings with their true square-root measure
factor; the derivative pairing retains the cutoff-weighted gradient
instead of introducing an unweighted gradient norm.
Reuse: actual Sobolev truncation and pinned Lp multiplier identities.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_lower_tail_base_support {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) :
    ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ →
      wkpBaseCoordinateCLM (nativeLowerTruncation u κ) x=0 := by
  filter_upwards [nativeLowerTruncation_base_ae u κ] with x hx houtside
  rw [hx,max_eq_right (sub_nonpos.mpr (le_of_not_gt houtside))]

theorem native_lower_tail_derivative_support {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ →
      wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u κ) x=0 := by
  filter_upwards [nativeLowerTruncation_derivative_ae u κ i] with x hx houtside
  rw [hx,if_neg houtside]

theorem native_lpSMul_lower_support {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (q : DerivLp n ∞ Ω) (v : DerivLp n 2 Ω)
    (hv : ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ → v x=0) :
    ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ → (q • v : DerivLp n 2 Ω) x=0 := by
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) q v,hv] with x hx hvx houtside
  simp only [smul_eq_mul,Pi.mul_apply] at hx
  rw [hx,hvx houtside,mul_zero]

theorem native_abs_inner_lower_tail_product_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f : DerivLp n 2 Ω) (q : DerivLp n ∞ Ω)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C) :
    |⟪f,q • wkpBaseCoordinateCLM (nativeLowerTruncation u κ)⟫_ℝ| ≤
      C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)*
        (‖q‖*‖wkpBaseCoordinateCLM (nativeLowerTruncation u κ)‖) := by
  have hs := native_lpSMul_lower_support u κ q _ (native_lower_tail_base_support u κ)
  have he := native_abs_inner_lower_measure_bound u κ f _ C hC hf hs
  exact he.trans (mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (by positivity))

theorem native_abs_inner_lower_derivative_product_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f : DerivLp n 2 Ω)
    (q d : DerivLp n ∞ Ω) (k : Fin n)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C) :
    |⟪f,q • (d • wkpCoordinateCLM (singleDerivIndex n k) (nativeLowerTruncation u κ))⟫_ℝ| ≤
      C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)*
        (‖d‖*‖q • wkpCoordinateCLM (singleDerivIndex n k) (nativeLowerTruncation u κ)‖) := by
  have hs0 := native_lower_tail_derivative_support u κ k
  have hs1 := native_lpSMul_lower_support u κ d _ hs0
  have hs := native_lpSMul_lower_support u κ q _ hs1
  have he := native_abs_inner_lower_measure_bound u κ f _ C hC hf hs
  rw [lpSMul_top_top_two_comm q d] at he
  rw [lpSMul_top_top_two_comm q d]
  exact he.trans (mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (by positivity))


end WeightedCalderon.CriticalRegularity
