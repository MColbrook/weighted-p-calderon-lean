module

public import ScalarSobolevLipschitz

/-!
# Actual scalar power on a Sobolev ball

Fourier-based Sobolev embedding supplies a uniform pointwise bound.
The smooth reaction is constructed, agrees with the literal real power
on that ball, and has proved quadratic and radius-dependent Lipschitz
Taylor estimates in the actual whole-space Sobolev norm.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.Composition
open SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

theorem exists_wholeHk_ae_bound (hk : (n : ℝ) < 2 * (k : ℝ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ U : WholeHk n k,
      ∀ᵐ x ∂volume, |baseRepresentative U x| ≤ A * ‖U‖ := by
  obtain ⟨A, hA, hbound⟩ := SobolevSpace.Product.exists_coordinate_lpNorm_bound hk
  refine ⟨A, hA, ?_⟩
  intro U
  have hm := SobolevSpace.Product.memLp_coordinate_derivativeExponent hk
    (Nat.zero_le k) (baseIndex n 0) U
  have hb := hbound 0 (Nat.zero_le k) (baseIndex n 0) U
  simp only [baseIndex_toList, List.length_nil, derivativeExponent_zero,
    DerivIndex.castOrder_baseIndex, domainMeasure, Measure.restrict_univ] at hm hb
  filter_upwards [ae_le_lpNorm_exponent_top hm] with x hx
  simpa only [Real.norm_eq_abs] using! hx.trans hb

theorem exists_wholeHk_small_ball (hk : (n : ℝ) < 2 * (k : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ U : WholeHk n k, ‖U‖ ≤ δ →
      ∀ᵐ x ∂volume, |baseRepresentative U x| ≤ 1 / 2 := by
  obtain ⟨A, hA, hb⟩ := exists_wholeHk_ae_bound hk
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let δ := (2 * A)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) hAp)
  have he : A * δ = 1 / 2 := by
    dsimp [δ]
    field_simp
  have hδ1 : δ ≤ 1 := by
    apply (inv_le_one₀ (mul_pos (by norm_num) hAp)).2
    linarith
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro U hU
  filter_upwards [hb U] with x hx
  exact hx.trans ((mul_le_mul_of_nonneg_left hU hAp.le).trans_eq he)

theorem exists_powerSobolevReaction
    (hk : (n : ℝ) < 2 * (k : ℝ)) (r : ℝ) :
    ∃ f : ℝ → ℝ, ∃ hf : ContDiff ℝ ∞ f, ∃ hf0 : f 0 = 0,
      HasDerivAt f r 0 ∧ ∃ δ Cq CL : ℝ,
        0 < δ ∧ δ ≤ 1 ∧ 0 ≤ Cq ∧ 0 ≤ CL ∧
        (∀ U : WholeHk n k, ‖U‖ ≤ δ →
          baseRepresentative (scalarSobolevReaction hk f hf hf0 U) =ᵐ[volume]
            (fun x => (1 + baseRepresentative U x) ^ r - 1)) ∧
        (∀ U : WholeHk n k, ‖U‖ ≤ 1 →
          ‖scalarSobolevReaction hk f hf hf0 U - r • U‖ ≤ Cq * ‖U‖ ^ 2) ∧
        (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
          ∀ U V : WholeHk n k, ‖U‖ ≤ ρ → ‖V‖ ≤ ρ →
            ‖(scalarSobolevReaction hk f hf hf0 U - r • U) -
              (scalarSobolevReaction hk f hf hf0 V - r • V)‖ ≤
                CL * ρ * ‖U - V‖) := by
  obtain ⟨f, hf, hf0, hd, hagree⟩ := exists_smooth_power_reaction r
  obtain ⟨δ, hδ, hδ1, hball⟩ := exists_wholeHk_small_ball hk
  obtain ⟨Cq, hCq, hquad⟩ :=
    exists_scalarSobolevReaction_quadratic_bound hk f hf hf0 r hd
  obtain ⟨CL, hCL, hlip⟩ :=
    exists_scalarSobolevReaction_remainder_lipschitz hk f hf hf0 r hd
  refine ⟨f, hf, hf0, hd, δ, Cq, CL, hδ, hδ1, hCq, hCL, ?_, hquad, hlip⟩
  intro U hU
  filter_upwards [scalarSobolevReaction_ae hk f hf hf0 U, hball U hU] with x hx hb
  exact hx.trans (hagree _ hb)


end

end WeightedCalderon.Nonlinear
