module

public import CappedRelativeEnergy

/-!
# Caccioppoli absorption with epsilon/cap-independent ratio constants

The true constitutive weight stays inside every energy and cost term.
Only min(1,p-1), max(1,p-1) and the prescribed log-weight derivative bounds
occur outside that weight. Thus no epsilon/L-dependent global ellipticity
ratio is introduced. This is a pointwise weak-H2 energy statement, without
an assumed gradient bound or original critical-background regularity.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actual_capped_relative_caccioppoli_pointwise {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (D1 D2 : ℝ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hb1 : ∀ x, ‖gradient b x‖ ≤ D1) (hb2 : ∀ x, ‖fderiv ℝ (gradient b) x‖ ≤ D2)
    (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ)
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη : Differentiable ℝ η) :
    ∀ᵐ x ∂domainMeasure n V,
      min 1 (p - 1) / 2 * (η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
        cappedGradientTestWeight r τ W x * weakSecondEnergy W x ≤
      cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W x -
        cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F x +
          cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x := by
  filter_upwards [actual_capped_relative_principal_energy_lower_ae W p ε L hp hε hL,
    cappedGradientPowerLoad_decomposition_ae hV hVb p ε L hp hε hL b hb hbc W F hF
      r τ (fun y => (η y) ^ 2)] with x hprincipal hload
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let H := weakHessianMap W x
  let T := cappedRegularizedTensor p 1 ε L a
  let A := cappedRegularizedFlux p 1 ε L a
  let C := fderiv ℝ (gradient b) x
  let α := cappedGradientTestWeight r τ W x
  let ρ := cappedConstitutiveWeight p ε L W x
  let m := min 1 (p - 1)
  let M := max 1 (p - 1)
  let θ := ρ * m
  let Λ := ρ * M
  let S := ∑ k : Fin n, ‖H (EuclideanSpace.single k 1)‖ ^ 2
  let P := ∑ k : Fin n, ⟪T (wkpGradientCLM (partialDerivCLM k W) x),
    weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ a) x k⟫_ℝ
  let X := ⟪T (H a), gradient η x⟫_ℝ
  let Y := ⟪T (H a), gradient b x⟫_ℝ + ⟪A, C a⟫_ℝ
  let Kf := (Λ * D1) ^ 2 / θ + Λ * D2
  let Kc := (2 * Λ * ‖gradient η x‖) ^ 2 / θ
  have hρ : 0 < ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1
  have hm : 0 < m := lt_min (by norm_num) (by linarith)
  have hM : 1 ≤ M := le_max_left _ _
  have hθ : 0 < θ := mul_pos hρ hm
  have hΛ : 0 ≤ Λ := mul_nonneg hρ.le (zero_le_one.trans hM)
  have hα : 0 ≤ α := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hS : S = weakSecondEnergy W x := by simp only [S, H, weakSecondEnergy, weakHessianMap_single]
  have hT : ‖T‖ ≤ Λ := by
    simpa only [one_mul, T, Λ, ρ, M, cappedConstitutiveWeight, a] using! capped_tensor_relative_opNorm_le p 1 ε L hp (by norm_num) hε hL a
  have hA : ‖A‖ ≤ Λ * ‖a‖ := by
    change ‖cappedRegularizedFlux p 1 ε L a‖ ≤ (ρ * M) * ‖a‖
    rw [cappedRegularizedFlux, one_mul, norm_smul]
    change ‖ρ‖ * ‖a‖ ≤ (ρ * M) * ‖a‖
    rw [Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_right (by nlinarith : ρ ≤ ρ * M) (norm_nonneg _)
  have hP : α * θ * S ≤ P := by
    rw [hS]
    convert! hprincipal r τ hr hτ using 1
    dsimp [θ]
    ring
  have hY : |Y| ≤ θ / 4 * S + Kf * ‖a‖ ^ 2 :=
    log_forcing_contraction_absorption T H C a A (gradient b x) θ Λ D1 D2
      hθ hΛ hD1 hD2 hT hA (hb1 x) (hb2 x)
  have hX : |2 * η x * X| ≤ θ / 4 * (η x) ^ 2 * S + Kc * ‖a‖ ^ 2 :=
    cutoff_cross_contraction_absorption T H a (gradient η x) θ Λ (η x) hθ hΛ hT
  have hE : cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W x =
      (η x) ^ 2 * P + α * (2 * η x * X) := by
    rw [cappedGradientPowerEnergy_decomposition, gradient_actual_square η hη, inner_smul_right]
    change (η x) ^ 2 * P + α * ((2 * η x) * X) = _
    ring
  have hLoad : cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F x =
      (η x) ^ 2 * α * Y := hload
  have hresult := radial_energy_two_quarter_absorption θ α (η x) S P X Y ‖a‖ Kf Kc hα hP hY hX
  let Kf0 := (M * D1) ^ 2 / m + M * D2
  let Kc0 := (2 * M * ‖gradient η x‖) ^ 2 / m
  have hKf : Kf = ρ * Kf0 := by
    dsimp [Kf, Kf0, Λ, θ]
    field_simp [hρ.ne', hm.ne']
  have hKc : Kc = ρ * Kc0 := by
    dsimp [Kc, Kc0, Λ, θ]
    field_simp [hρ.ne', hm.ne']
  have hcost : cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η W x =
      α * ‖a‖ ^ 2 * ((η x) ^ 2 * Kf + Kc) := by
    change ρ * α * ‖a‖ ^ 2 * ((η x) ^ 2 * Kf0 + Kc0) = _
    rw [hKf, hKc]
    ring
  rw [hS, ← hcost] at hresult
  rw [hE, hLoad]
  convert! hresult using 1
  change m / 2 * (η x) ^ 2 * ρ * α * weakSecondEnergy W x =
    θ / 2 * (η x) ^ 2 * α * weakSecondEnergy W x
  dsimp [θ]
  ring

end WeightedCalderon.CriticalRegularity
