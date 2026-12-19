module

public import CappedRelativeTensorNorm
public import CappedGradientCaccioppoliPointwise

/-!
# Relative ellipticity retains the constitutive weight

The lower and upper ellipticity factors are min(1,p-1) and max(1,p-1),
multiplied by the same genuine constitutive weight. The radial-test
principal energy retains this weight. Consequently the ratio constants do
not depend on epsilon, L or a gradient bound. No claim that the weight
itself has an epsilon/L-uniform positive lower bound is made.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cappedConstitutiveWeight {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedGradientBase ε L (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ ((p - 2) / 2)

def cappedRelativeCaccioppoliCost {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ D1 D2 : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let m := min 1 (p - 1)
  let M := max 1 (p - 1)
  cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
    ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2 *
      ((η x) ^ 2 * ((M * D1) ^ 2 / m + M * D2) + (2 * M * ‖gradient η x‖) ^ 2 / m)

theorem capped_tensor_relative_opNorm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (p γ ε L : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖cappedRegularizedTensor p γ ε L a‖ ≤
      (γ * cappedGradientBase ε L a ^ ((p - 2) / 2)) * max 1 (p - 1) := by
  have hpow : 0 ≤ cappedGradientBase ε L a ^ ((p - 2) / 2) :=
    (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _).le
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hγ hpow) (zero_le_one.trans (le_max_left _ _)))
  intro v
  exact capped_tensor_apply_relative_norm_le p γ ε L hp hγ hε hL a v

theorem capped_constitutive_weight_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : E => cappedGradientBase ε L a ^ ((p - 2) / 2)) := by
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun a : E => ‖a‖ ^ 2) := contDiff_norm_sq ℝ
  have hB : ContDiff ℝ (⊤ : ℕ∞) (cappedGradientBase ε L : E → ℝ) :=
    contDiff_const.add ((contDiff_const.mul hS).div (contDiff_const.add hS)
      (fun a => (add_pos_of_pos_of_nonneg hL (sq_nonneg ‖a‖)).ne'))
  exact hB.rpow_const_of_ne (fun a => (cappedGradientBase_pos ε L hε hL a).ne')

theorem cappedConstitutiveWeight_bounds {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    0 < cappedConstitutiveWeight p ε L W x ∧
      cappedConstitutiveWeight p ε L W x ≤
        max (ε ^ ((p - 2) / 2)) ((ε + L) ^ ((p - 2) / 2)) :=
  ⟨Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL _) _,
    (cappedGradientBase_rpow_bounds ((p - 2) / 2) ε L hε hL _).2⟩

theorem actual_capped_relative_principal_energy_lower_ae {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (W : WkpSpaceOn n 2 2 V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) :
    ∀ᵐ x ∂domainMeasure n V, ∀ (r τ : ℝ), 0 ≤ r → 0 < τ →
      cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
        min 1 (p - 1) * weakSecondEnergy W x ≤
      ∑ k : Fin n, ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x),
        weakRadialTestGradient W (cappedRegularizedTensor (r + 2) 1 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) x k⟫_ℝ := by
  filter_upwards [actual_capped_gradient_principal_energy_lower_ae W] with x hx
  intro r τ hr hτ
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let ρ := cappedConstitutiveWeight p ε L W x
  let m := min 1 (p - 1)
  have hρ : 0 < ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1
  have hm : 0 < m := lt_min (by norm_num) (by linarith)
  have hcoercive (v : EuclideanSpace ℝ (Fin n)) :
      (ρ * m) * ‖v‖ ^ 2 ≤ ⟪cappedRegularizedTensor p 1 ε L a v, v⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [one_mul, ρ, m, cappedConstitutiveWeight, a] using!
      (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL a v).1
  have hh := hx (cappedRegularizedTensor p 1 ε L a) (ρ * m) (mul_pos hρ hm).le hcoercive a r τ hr hτ
  convert! hh using 1
  change ρ * cappedGradientTestWeight r τ W x * m * weakSecondEnergy W x =
    cappedGradientTestWeight r τ W x * (ρ * m) * weakSecondEnergy W x
  ring


end WeightedCalderon.CriticalRegularity
