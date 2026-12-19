module

public import ModelPrincipalBridge
public import TestSemiclassicalNorm

/-!
# The full compact-test semiclassical H2 model adjoint estimate

The constant is explicit in the dimension, p and the ellipticity bounds
of k, and is independent of h and K. The hypotheses K>=1, hK<=1,
and h K L<=p/4 are precisely the source slab restrictions.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem model_scaled_base_bound (p h K : ℝ) (hp : 0 < p) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k)
    (hpotential : ∀ x ∈ Ω, p / 4 ≤ |axialPotential p h K a x|) (φ : SmoothTest Ω) :
    (h * Real.sqrt K) * ‖toL2 φ‖ ≤ (2 / p) *
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
  have hb := (model_adjoint_L2_coercivity p h K hp.le hh hK a b hab k hk hpotential φ).1
  calc
    _ = (2 / p) * ((p / 2 * h * Real.sqrt K) * ‖toL2 φ‖) := by
      field_simp [hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

def modelSecondEstimateConstant (p κ C : ℝ) : ℝ :=
  principalDerivativeConstant κ C * (1 + modelPotentialBound p * (2 / p))

theorem model_scaled_second_bound (p h K L : ℝ) (hp : 0 < p) (hh : 0 ≤ h)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (i j : Fin n) (φ : SmoothTest Ω) :
    (h * Real.sqrt K) *
        ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ ≤
      modelSecondEstimateConstant p κ C *
        ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hpot (x : Space n) (hx : x ∈ Ω) :=
    axialPotential_slab_bounds p h K L hp.le hh hK0 hslabsmall a x (hslab x hx)
  have hc := model_adjoint_L2_coercivity p h K hp.le hh hK0 a b hab k hk
    (fun x hx => (hpot x hx).1) φ
  have hb := model_scaled_base_bound p h K hp hh hK0 a b hab k hk
    (fun x hx => (hpot x hx).1) φ
  have hτ : 0 ≤ h * Real.sqrt K := mul_nonneg hh (Real.sqrt_nonneg _)
  have hτone : h * Real.sqrt K ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hK)) hh).trans hKsmall
  have hS : (h * Real.sqrt K) * ‖toL2 (modelSymmetric p h K a b k hk φ)‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
    calc
      _ ≤ 1 * ‖toL2 (modelSymmetric p h K a b k hk φ)‖ :=
        mul_le_mul_of_nonneg_right hτone (norm_nonneg _)
      _ = ‖toL2 (modelSymmetric p h K a b k hk φ)‖ := one_mul _
      _ ≤ _ := hc.2
  have hm := principalPositive_mixed_bound h a b hab k hk κ C hκ hC hlower hupper i j φ
  have hP := model_principal_bound p h K hp.le a b k hk (fun x hx => (hpot x hx).2) φ
  have hCD := principalDerivativeConstant_nonneg κ C hκ hC
  have hV : 0 ≤ modelPotentialBound p := by unfold modelPotentialBound; positivity
  calc
    _ ≤ (h * Real.sqrt K) * (principalDerivativeConstant κ C *
        (‖toL2 (modelSymmetric p h K a b k hk φ)‖ + modelPotentialBound p * ‖toL2 φ‖)) :=
      mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left hP hCD)) hτ
    _ = principalDerivativeConstant κ C *
        ((h * Real.sqrt K) * ‖toL2 (modelSymmetric p h K a b k hk φ)‖ +
          modelPotentialBound p * ((h * Real.sqrt K) * ‖toL2 φ‖)) := by ring
    _ ≤ principalDerivativeConstant κ C *
        (‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ +
          modelPotentialBound p * ((2 / p) *
            ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hS (mul_le_mul_of_nonneg_left hb hV)) hCD
    _ = _ := by unfold modelSecondEstimateConstant; ring

theorem scaled_first_norm_le_second_add_base (h : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    ‖toL2 (h • coordinateTestDerivative i φ)‖ ≤
      ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖ +
        ‖toL2 φ‖ := by
  have hi := pairing_scaledAxial_twice h i φ
  rw [scaledAxial_square_apply] at hi
  change pairing (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ)) φ =
    -pairing (h • coordinateTestDerivative i φ) (h • coordinateTestDerivative i φ) at hi
  have hcs := toL2_pairing_le
    (-(h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))) φ
  rw [pairing_neg_left, map_neg, norm_neg] at hcs
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [toL2_norm_sq]
  nlinarith [sq_nonneg ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖,
    sq_nonneg ‖toL2 φ‖]

def modelH2EstimateConstant (n : ℕ) (p κ C : ℝ) : ℝ :=
  2 / p + (n : ℝ) * (modelSecondEstimateConstant p κ C + 2 / p) +
    (n : ℝ) ^ 2 * modelSecondEstimateConstant p κ C

theorem modelH2EstimateConstant_pos (n : ℕ) (p κ C : ℝ)
    (hp : 0 < p) (hκ : 0 < κ) (hC : 0 ≤ C) :
    0 < modelH2EstimateConstant n p κ C := by
  unfold modelH2EstimateConstant modelSecondEstimateConstant principalDerivativeConstant
    modelPotentialBound
  positivity

theorem model_adjoint_H2_estimate (p h K L : ℝ) (hp : 0 < p) (hh : 0 ≤ h)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C) (φ : SmoothTest Ω) :
    (h * Real.sqrt K) * testH2Norm h φ ≤ modelH2EstimateConstant n p κ C *
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hτ : 0 ≤ h * Real.sqrt K := mul_nonneg hh (Real.sqrt_nonneg _)
  have hpot (x : Space n) (hx : x ∈ Ω) :=
    (axialPotential_slab_bounds p h K L hp.le hh hK0 hslabsmall a x (hslab x hx)).1
  have hb := model_scaled_base_bound p h K hp hh hK0 a b hab k hk hpot φ
  have hsecond (i j : Fin n) := model_scaled_second_bound p h K L hp hh hK hKsmall
    hslabsmall a b hab hslab k hk κ C hκ hC hlower hupper i j φ
  have hfirst (i : Fin n) :
      (h * Real.sqrt K) * ‖toL2 (h • coordinateTestDerivative i φ)‖ ≤
        (modelSecondEstimateConstant p κ C + 2 / p) *
          ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
    calc
      _ ≤ (h * Real.sqrt K) *
          (‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖ +
            ‖toL2 φ‖) :=
        mul_le_mul_of_nonneg_left (scaled_first_norm_le_second_add_base h i φ) hτ
      _ = (h * Real.sqrt K) *
          ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative i φ))‖ +
            (h * Real.sqrt K) * ‖toL2 φ‖ := mul_add _ _ _
      _ ≤ modelSecondEstimateConstant p κ C *
          ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ +
            (2 / p) * ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ :=
        add_le_add (hsecond i i) hb
      _ = _ := by ring
  calc
    _ = (h * Real.sqrt K) * ‖toL2 φ‖ +
        (∑ i : Fin n, (h * Real.sqrt K) * ‖toL2 (h • coordinateTestDerivative i φ)‖) +
        ∑ i : Fin n, ∑ j : Fin n, (h * Real.sqrt K) *
          ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ := by
      simp only [testH2Norm, mul_add, Finset.mul_sum]
    _ ≤ (2 / p) * ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ +
        (∑ _i : Fin n, (modelSecondEstimateConstant p κ C + 2 / p) *
          ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖) +
        ∑ _i : Fin n, ∑ _j : Fin n, modelSecondEstimateConstant p κ C *
          ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ :=
      add_le_add (add_le_add hb (Finset.sum_le_sum (fun i hi => hfirst i)))
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hsecond i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold modelH2EstimateConstant
      ring


end

end WeightedCalderon.CompactTest
