module

public import BoundaryFormBounds

/-! Explicit all-p ellipticity constants for an actual globally noncritical
background. Real-power monotonicity on [δ,N] gives both coefficient bounds;
the actual square-root tensor is then a bounded and coercive L2 multiplier.
These are algebraic/integral conclusions from displayed pointwise bounds,
not an assumed uniformly elliptic PDE or an assumed inverse operator. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def uniformTensorLower (p c δ N : ℝ) : ℝ :=
  c * min (δ ^ (p - 2)) (N ^ (p - 2)) * min 1 (p - 1)

def uniformTensorUpper (p C δ N : ℝ) : ℝ :=
  C * max (δ ^ (p - 2)) (N ^ (p - 2)) * max 1 (p - 1)

theorem uniformTensorLower_pos (p c δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hδ : 0 < δ) (hN : 0 < N) :
    0 < uniformTensorLower p c δ N := by
  unfold uniformTensorLower
  exact mul_pos (mul_pos hc (lt_min (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hN _)))
    (lt_min zero_lt_one (sub_pos.mpr hp))

theorem uniformTensorUpper_nonneg (p C δ N : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N) :
    0 ≤ uniformTensorUpper p C δ N := by
  unfold uniformTensorUpper
  positivity

theorem rpow_between_min_max (p δ N : ℝ) (hδ : 0 < δ) (hN : 0 < N)
    (a : E) (halo : δ ≤ ‖a‖) (hahi : ‖a‖ ≤ N) :
    min (δ ^ (p - 2)) (N ^ (p - 2)) ≤ ‖a‖ ^ (p - 2) ∧
      ‖a‖ ^ (p - 2) ≤ max (δ ^ (p - 2)) (N ^ (p - 2)) := by
  by_cases hp : 2 ≤ p
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hδ.le halo (sub_nonneg.mpr hp)),
      (Real.rpow_le_rpow (norm_nonneg _) hahi (sub_nonneg.mpr hp)).trans (le_max_right _ _)⟩
  · have hq : p - 2 ≤ 0 := by linarith
    exact ⟨(min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hδ halo) hahi hq),
      (Real.rpow_le_rpow_of_nonpos hδ halo hq).trans (le_max_left _ _)⟩

theorem uniformTensor_coefficient_bounds (p c C δ N γ : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (a : E) (hγlo : c ≤ γ) (hγhi : γ ≤ C) (halo : δ ≤ ‖a‖) (hahi : ‖a‖ ≤ N) :
    uniformTensorLower p c δ N ≤ γ * ‖a‖ ^ (p - 2) * min 1 (p - 1) ∧
      γ * ‖a‖ ^ (p - 2) * max 1 (p - 1) ≤ uniformTensorUpper p C δ N := by
  obtain ⟨hpowlo, hpowhi⟩ := rpow_between_min_max p δ N hδ hN a halo hahi
  have hγ : 0 ≤ γ := (lt_of_lt_of_le hc hγlo).le
  have hmin : 0 ≤ min 1 (p - 1) := (lt_min zero_lt_one (sub_pos.mpr hp)).le
  have hmax : 0 ≤ max 1 (p - 1) := zero_le_one.trans (le_max_left _ _)
  exact ⟨mul_le_mul_of_nonneg_right
    (mul_le_mul hγlo hpowlo (le_min (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hN.le _)) hγ) hmin,
    mul_le_mul_of_nonneg_right (mul_le_mul hγhi hpowhi (Real.rpow_nonneg (norm_nonneg _) _) hC) hmax⟩

def uniformTensorSqrtLpTwo (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : X → ℝ) (a : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hγlo : ∀ᵐ x ∂μ, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (halo : ∀ᵐ x ∂μ, δ ≤ ‖a x‖) (hahi : ∀ᵐ x ∂μ, ‖a x‖ ≤ N) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  cutoffTensorSqrtLpTwo p (uniformTensorUpper p C δ N) hp
    (uniformTensorUpper_nonneg p C δ N hC hδ hN) (fun _ => 1) γ a
    aestronglyMeasurable_const hγm ham (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) (by
      filter_upwards [hγlo, hγhi, halo, hahi] with x hγlox hγhix halox hahix
      simpa only [one_pow, one_mul] using
        (uniformTensor_coefficient_bounds p c C δ N (γ x) hp hc hC hδ hN (a x) hγlox hγhix halox hahix).2)

theorem coeFn_uniformTensorSqrtLpTwo (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : X → ℝ) (a : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hγlo : ∀ᵐ x ∂μ, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (halo : ∀ᵐ x ∂μ, δ ≤ ‖a x‖) (hahi : ∀ᵐ x ∂μ, ‖a x‖ ≤ N) (b : Lp E 2 μ) :
    (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b : X → E)
      =ᵐ[μ] (fun x => tensorSqrt p (γ x) (a x) (b x)) := by
  have hraw : (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b : X → E)
      =ᵐ[μ] (fun x => (1 : ℝ) • tensorSqrt p (γ x) (a x) (b x)) := by
    unfold uniformTensorSqrtLpTwo cutoffTensorSqrtLpTwo
    exact coeFn_cutoffTensorSqrtLpTwoLinear p (uniformTensorUpper p C δ N) hp (fun _ => 1) γ a
      aestronglyMeasurable_const hγm ham (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) (by
        filter_upwards [hγlo, hγhi, halo, hahi] with x hγlox hγhix halox hahix
        simpa only [one_pow, one_mul] using
          (uniformTensor_coefficient_bounds p c C δ N (γ x) hp hc hC hδ hN (a x) hγlox hγhix halox hahix).2) b
  exact hraw.mono (fun x hx => by simpa only [one_smul] using hx)

theorem uniformTensorSqrtLpTwo_coercive (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : X → ℝ) (a : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hγlo : ∀ᵐ x ∂μ, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (halo : ∀ᵐ x ∂μ, δ ≤ ‖a x‖) (hahi : ∀ᵐ x ∂μ, ‖a x‖ ≤ N) (b : Lp E 2 μ) :
    ‖b‖ ≤ (Real.sqrt (uniformTensorLower p c δ N))⁻¹ *
      ‖uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b‖ := by
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  let k := uniformTensorLower p c δ N
  have hk : 0 < k := uniformTensorLower_pos p c δ N hp hc hδ hN
  have hpoint : ∀ᵐ x ∂μ, k * ‖b x‖ ^ 2 ≤ ‖T b x‖ ^ 2 := by
    filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b,
      hγlo, hγhi, halo, hahi] with x hTx hγlox hγhix halox hahix
    have hγx : 0 ≤ γ x := (lt_of_lt_of_le hc hγlox).le
    have hax : a x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ halox))
    have hb := (fluxDerivative_bounds p (γ x) hγx (a x) (b x) hax).1
    have hlo := (uniformTensor_coefficient_bounds p c C δ N (γ x) hp hc hC hδ hN (a x) hγlox hγhix halox hahix).1
    calc
      _ ≤ (γ x * ‖a x‖ ^ (p - 2) * min 1 (p - 1)) * ‖b x‖ ^ 2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
      _ ≤ ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ := hb
      _ = _ := (tensorSqrt_norm_sq p (γ x) hp hγx (a x) (b x)).symm.trans (congrArg (fun z : E => ‖z‖ ^ 2) hTx.symm)
  have hbi : Integrable (fun x => ‖b x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) b b
  have hTi : Integrable (fun x => ‖T b x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (T b) (T b)
  have hbound := integral_mono_ae (hbi.const_mul k) hTi hpoint
  rw [integral_const_mul] at hbound
  have hnorm (v : Lp E 2 μ) : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm
  rw [hnorm b, hnorm (T b)] at hbound
  have hsqrt : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hprod : Real.sqrt k * ‖b‖ ≤ ‖T b‖ := by
    apply (sq_le_sq₀ (mul_nonneg hsqrt.le (norm_nonneg _)) (norm_nonneg _)).mp
    rwa [mul_pow, Real.sq_sqrt hk.le]
  exact (le_inv_mul_iff₀ hsqrt).mpr hprod

end WeightedCalderon

end
