module

public import CappedGradientEnergyDecomposition
public import CappedCaccioppoliAlgebra

/-!
# Pointwise Caccioppoli absorption for the actual weak gradient-power identity

The true differentiated logarithmic forcing, actual capped tensor budget,
positive radial principal energy, and exact Young inequalities imply the
pointwise estimate whose integral gives the gradient-power Caccioppoli
bound. Only the prescribed log-weight's genuine first and second derivative
bounds are inputs here; they are constructed separately from compact
smoothness. No bound or classical derivative of a PDE unknown is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def weakSecondEnergy {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, ‖wkpGradientCLM (partialDerivCLM k W) x‖ ^ 2

def cappedGradientTestWeight {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (r τ : ℝ) (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedGradientBase 1 τ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r / 2)

def cappedCaccioppoliCost {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ D1 D2 : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let θ := cappedLowerConstant p 1 ε L
  let Λ : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  cappedGradientTestWeight r τ W x *
    ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2 *
      ((η x) ^ 2 * ((Λ * D1) ^ 2 / θ + Λ * D2) + (2 * Λ * ‖gradient η x‖) ^ 2 / θ)

theorem radial_energy_two_quarter_absorption
    (θ α t S P X Y q Kf Kc : ℝ) (hα : 0 ≤ α)
    (hP : α * θ * S ≤ P)
    (hY : |Y| ≤ θ / 4 * S + Kf * q ^ 2)
    (hX : |2 * t * X| ≤ θ / 4 * t ^ 2 * S + Kc * q ^ 2) :
    θ / 2 * t ^ 2 * α * S ≤
      (t ^ 2 * P + α * (2 * t * X)) - t ^ 2 * α * Y +
        α * q ^ 2 * (t ^ 2 * Kf + Kc) := by
  have hp := mul_le_mul_of_nonneg_left hP (sq_nonneg t)
  have hy := mul_le_mul_of_nonneg_left ((le_abs_self Y).trans hY)
    (mul_nonneg (sq_nonneg t) hα)
  have hx0 : -(θ / 4 * t ^ 2 * S + Kc * q ^ 2) ≤ 2 * t * X := by
    simpa only [neg_neg] using neg_le_neg ((neg_le_abs (2 * t * X)).trans hX)
  have hx := mul_le_mul_of_nonneg_left hx0 hα
  nlinarith only [hp, hy, hx]

theorem actual_capped_gradient_caccioppoli_pointwise {n : ℕ}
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
      cappedLowerConstant p 1 ε L / 2 * (η x) ^ 2 *
        cappedGradientTestWeight r τ W x * weakSecondEnergy W x ≤
      cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W x -
        cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F x +
          cappedCaccioppoliCost p ε L r τ D1 D2 η W x := by
  filter_upwards [actual_capped_solution_principal_energy_lower_ae W p ε L hp hε hL,
    cappedGradientPowerLoad_decomposition_ae hV hVb p ε L hp hε hL b hb hbc W F hF
      r τ (fun y => (η y) ^ 2)] with x hprincipal hload
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let H := weakHessianMap W x
  let T := cappedRegularizedTensor p 1 ε L a
  let A := cappedRegularizedFlux p 1 ε L a
  let C := fderiv ℝ (gradient b) x
  let α := cappedGradientTestWeight r τ W x
  let θ := cappedLowerConstant p 1 ε L
  let Λ : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  let S := ∑ k : Fin n, ‖H (EuclideanSpace.single k 1)‖ ^ 2
  let P := ∑ k : Fin n, ⟪T (wkpGradientCLM (partialDerivCLM k W) x),
    weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ a) x k⟫_ℝ
  let X := ⟪T (H a), gradient η x⟫_ℝ
  let Y := ⟪T (H a), gradient b x⟫_ℝ + ⟪A, C a⟫_ℝ
  let Kf := (Λ * D1) ^ 2 / θ + Λ * D2
  let Kc := (2 * Λ * ‖gradient η x‖) ^ 2 / θ
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  have hα : 0 ≤ α := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hS : S = weakSecondEnergy W x := by simp only [S, H, weakSecondEnergy, weakHessianMap_single]
  have hT : ‖T‖ ≤ Λ := cappedRegularizedTensor_norm_le p 1 ε L hp (by norm_num) hε hL a
  have hA : ‖A‖ ≤ Λ * ‖a‖ := cappedRegularizedFlux_linear_growth p 1 ε L hp (by norm_num) hε hL a
  have hP : α * θ * S ≤ P := by
    rw [hS]
    exact hprincipal r τ hr hτ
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
  rw [hS] at hresult
  rw [hE, hLoad]
  exact hresult


end WeightedCalderon.CriticalRegularity
