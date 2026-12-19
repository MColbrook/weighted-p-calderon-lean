module

public import ModelCoercivity
public import FlatDerivativeEnergy

/-!
# Uniform product-operator estimates without fast coefficient derivatives

The actual operator is -h^2 d_b^2 + k(x_b/h) J with
J = -h^2 sum over I of d_j^2. The estimates use the positive
cross term <(-h^2 d_b^2) phi, J phi> and literal L2
Cauchy-Schwarz, with no derivative bound on k.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem toL2_pairing_le (φ ψ : SmoothTest Ω) :
    pairing φ ψ ≤ ‖toL2 φ‖ * ‖toL2 ψ‖ := by
  rw [← toL2_inner]
  exact real_inner_le_norm _ _

theorem toL2_multiplier_norm_le (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x ∈ Ω, |a x| ≤ C) (φ : SmoothTest Ω) :
    ‖toL2 (multiplier a ha φ)‖ ≤ C * ‖toL2 φ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [toL2_norm_sq, mul_pow, toL2_norm_sq]
  unfold pairing
  rw [← integral_const_mul]
  apply integral_mono (pairing_integrable (multiplier a ha φ) (multiplier a ha φ))
    ((pairing_integrable φ φ).const_mul (C ^ 2))
  intro x
  change (a x * φ x) * (a x * φ x) ≤ C ^ 2 * (φ x * φ x)
  by_cases hx : x ∈ Ω
  · have hs : a x ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hbound x hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (φ x))]
  · have hφ : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    simp [hφ]

def productPositive (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  positiveFlatLaplacian h {b} +
    (fastMultiplier k hk h b).comp (positiveFlatLaplacian h I)

theorem productPositive_apply (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    productPositive h b I k hk φ =
      positiveFlatLaplacian h {b} φ +
        fastMultiplier k hk h b (positiveFlatLaplacian h I φ) := rfl

theorem productPositive_transverse_bound (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ : ℝ) (hκ : 0 < κ)
    (hbound : ∀ s, κ ≤ k s) (φ : SmoothTest Ω) :
    κ * ‖toL2 (positiveFlatLaplacian h I φ)‖ ≤
      ‖toL2 (productPositive h b I k hk φ)‖ := by
  let Jφ := positiveFlatLaplacian h I φ
  have hm : κ * pairing Jφ Jφ ≤ pairing (fastMultiplier k hk h b Jφ) Jφ :=
    pairing_weighted_lower (fastCoefficient k h b) (fastCoefficient_contDiff k hk h b)
      κ (fun x => hbound _) Jφ
  have hpos := pairing_positiveFlat_cross_nonneg h {b} I φ
  have hlower : κ * ‖toL2 Jφ‖ ^ 2 ≤
      pairing (productPositive h b I k hk φ) Jφ := by
    rw [toL2_norm_sq, productPositive_apply, pairing_add_left]
    exact hm.trans (le_add_of_nonneg_left hpos)
  have hc := hlower.trans (toL2_pairing_le (productPositive h b I k hk φ) Jφ)
  by_cases hj : ‖toL2 Jφ‖ = 0
  · have hz : κ * ‖toL2 Jφ‖ = 0 := by rw [hj, mul_zero]
    exact (le_of_eq hz).trans (norm_nonneg _)
  · have hjpos : 0 < ‖toL2 Jφ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)
    by_contra hn
    have hg : ‖toL2 (productPositive h b I k hk φ)‖ < κ * ‖toL2 Jφ‖ :=
      lt_of_not_ge hn
    have hp : 0 < (κ * ‖toL2 Jφ‖ - ‖toL2 (productPositive h b I k hk φ)‖) *
        ‖toL2 Jφ‖ := mul_pos (sub_pos.mpr hg) hjpos
    nlinarith only [hc, hp]

theorem productPositive_coordinate_bound (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C) (φ : SmoothTest Ω) :
    ‖toL2 (positiveFlatLaplacian h {b} φ)‖ ≤
      (1 + C / κ) * ‖toL2 (productPositive h b I k hk φ)‖ := by
  let Jφ := positiveFlatLaplacian h I φ
  let Lφ := productPositive h b I k hk φ
  have hj : ‖toL2 Jφ‖ ≤ ‖toL2 Lφ‖ / κ := by
    apply (le_div_iff₀ hκ).mpr
    simpa only [mul_comm] using productPositive_transverse_bound h b I k hk κ hκ hlower φ
  have hm := toL2_multiplier_norm_le (fastCoefficient k h b)
    (fastCoefficient_contDiff k hk h b) C hC (fun x hx => hupper _) Jφ
  have heq : toL2 (positiveFlatLaplacian h {b} φ) =
      toL2 Lφ - toL2 (fastMultiplier k hk h b Jφ) := by
    apply (eq_sub_iff_add_eq).mpr
    change _ = toL2 (positiveFlatLaplacian h {b} φ + fastMultiplier k hk h b Jφ)
    rw [map_add]
  rw [heq]
  calc
    _ ≤ ‖toL2 Lφ‖ + ‖toL2 (fastMultiplier k hk h b Jφ)‖ := norm_sub_le _ _
    _ ≤ ‖toL2 Lφ‖ + C * ‖toL2 Jφ‖ := add_le_add le_rfl hm
    _ ≤ ‖toL2 Lφ‖ + C * (‖toL2 Lφ‖ / κ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hC)
    _ = _ := by dsimp only [Lφ]; ring


end

end WeightedCalderon.CompactTest
