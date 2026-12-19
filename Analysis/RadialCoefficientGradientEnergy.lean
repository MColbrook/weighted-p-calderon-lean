/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

public import PDE.Elliptic.Regularity.Interior.Schauder.Constant.BallEnergy
public import RadialFrozenCoefficientMeanError
import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.BallEnergy

/-! Actual mean-gradient energy estimate from Variable/Energy.lean.
Adapted by Codex AI from the indicated pinned PDEAtlas proof, Apache-2.0.
Actual radial oscillation bounds replace pairwise Holder hypotheses;
the actual all-H10-test equation, constructed comparison and genuine weak
gradient remain. This is not a boundary regularity certificate. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric SobolevSpace
open PDE.Elliptic.Regularity.Campanato
open scoped Sobolev ENNReal NNReal InnerProductSpace

namespace WeightedCalderon.CriticalRegularity
open SobolevSpace.GraphSpace

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [Fact (0 < n)]


theorem exists_gradient_mean_energy_of_radial_coefficients
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0)) {α Λ : ℝ}
    (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : ℝ^n) (R : ℝ), 0 < R →
      ∀ (a : Fin n → Fin n → DerivLp n ∞ (ball z R))
        (A : Fin n → Fin n → ℝ^n → ℝ) (δA δF : ℝ),
        0 ≤ δA → 0 ≤ δF →
        (∀ i j, ∀ x ∈ ball z R, ‖A i j x - A i j z‖ ≤ δA) →
        (∀ i j, (a i j : ℝ^n → ℝ) =ᵐ[domainMeasure n (ball z R)] A i j) →
        (∀ i j, ‖A i j z‖ ≤ Λ) →
        (∀ ξ : Fin n → ℝ,
          α * ∑ i, ξ i * ξ i ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i) →
      ∀ (u : H¹(ball z R)) (F : Fin n → DerivLp n 2 (ball z R))
        (f : Fin n → ℝ^n → ℝ),
        (∀ i, ∀ x ∈ ball z R, ‖f i x - f i z‖ ≤ δF) →
        (∀ i, (F i : ℝ^n → ℝ) =ᵐ[domainMeasure n (ball z R)] f i) →
        (∀ v : H¹₀(ball z R),
          interiorVariableCoeffForm (multiplicationCoefficientOperator a) u v =
            ∑ i, ⟪F i, derivCoordCLM i v⟫_ℝ) →
      ∀ (r : ℝ), 0 < r → r ≤ R / 4 →
        (∑ i, ⨍ x in ball z r, ‖wkpCoordinateCLM (singleDerivIndex n i) u x‖ ^ 2) ≤
        4 * C * (∑ i, ⨍ x in ball z R,
          ‖wkpCoordinateCLM (singleDerivIndex n i) u x‖ ^ 2) +
        n * (2 * (R / r) ^ n + 4 * C) *
          ((2 * n * (δF) ^ 2 +
            2 * (n : ℝ) ^ 2 * (δA) ^ 2 *
              ((volume.real (ball z R))⁻¹ *
                ∑ j, ‖wkpCoordinateCLM (singleDerivIndex n j) u‖ ^ 2)) / α ^ 2) := by
  classical
  obtain ⟨C, hC, hdecay⟩ :=
    exists_ball_gradient_mean_energy_of_constant_coefficients hq2 hq hα hΛ
  refine ⟨C, hC, ?_⟩
  intro z R hR a A δA δF hδA hδF hA hrep hAz hell u F f hf hF hu r hr hrR
  obtain ⟨b, w, hb, hbEll, hbΛ, hhom, herr⟩ :=
    exists_radial_frozen_comparison_with_mean_error Fact.out z hR a A δA δF hδA hδF hA hrep hα hΛ hAz hell
      u F f hf hF hu
  let H : H¹(ball z R) := u - (w : H¹(ball z R))
  let E : ℝ := (2 * n * (δF) ^ 2 +
    2 * (n : ℝ) ^ 2 * (δA) ^ 2 *
      ((volume.real (ball z R))⁻¹ *
        ∑ j, ‖wkpCoordinateCLM (singleDerivIndex n j) u‖ ^ 2)) / α ^ 2
  have hcoordinate (i : Fin n) :
      (⨍ x in ball z r, ‖wkpCoordinateCLM (singleDerivIndex n i) u x‖ ^ 2) ≤
      4 * C * (⨍ x in ball z R, ‖wkpCoordinateCLM (singleDerivIndex n i) u x‖ ^ 2) +
        (2 * (R / r) ^ n + 4 * C) * E := by
    simpa only [sub_zero] using
      setAverage_norm_sub_sq_le_of_comparison_decay (c := 0) (c' := 0) hr
        (by linarith : r ≤ R) (Lp.memLp (wkpCoordinateCLM (singleDerivIndex n i) u))
        (Lp.memLp (wkpCoordinateCLM (singleDerivIndex n i) H)) hC.le (herr i)
        (by simpa only [sub_zero] using
          hdecay z R hR b (fun j k ↦ A j k z) hb hbΛ hbEll H hhom i r hr hrR)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hcoordinate i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at hsum
  refine hsum.trans_eq ?_
  dsimp only [E]
  ring

end WeightedCalderon.CriticalRegularity
