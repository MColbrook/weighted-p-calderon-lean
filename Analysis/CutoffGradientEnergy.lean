/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team; explicit energy assembly by Codex AI
-/

module

public import ExplicitCaccioppoli

/-! The exact actual cutoff-gradient energy inequality, before choosing a
coarse constant. It exposes the energy step in the attributed PDEAtlas proof
(Energy.lean:51–153 at immutable pin5667695a5658fd715b2b0066e961f33fe056b258).
Keeping the quadratic inequality permits the sharp semiclassical h-gradient
bound when principal/drift coefficients have sizes h²/h. The input state
and weak full equation are actual Sobolev/integral objects. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.DifferenceQuotient

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def cutoffGradientNorm (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (u : H¹(Ω)) : ℝ :=
  ‖(WithLp.toLp 2 (fun i : Fin n ↦ testFunctionLpTop (n := n) (Ω := Ω) η •
    wkpCoordinateCLM (singleDerivIndex n i) u) : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω))‖

def cutoffMixedConstant (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) : ℝ :=
  2 * (∑ i, ∑ j, ‖a i j‖ * ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖) +
    (∑ i, ‖b i‖) * ‖testFunctionLpTop (n := n) (Ω := Ω) η‖

def cutoffDataConstant (c : DerivLp n ∞ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) : ℝ :=
  (‖c‖ + 1) * ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ^ 2

theorem cutoffGradient_coordinate_le
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (u : H¹(Ω)) (i : Fin n) :
    ‖testFunctionLpTop (n := n) (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u‖ ≤
      cutoffGradientNorm η u :=
  PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin n ↦ testFunctionLpTop (n := n) (Ω := Ω) η •
    wkpCoordinateCLM (singleDerivIndex n i) u) : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω)) i

theorem cutoff_gradient_energy
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω) {alpha : ℝ} (ha : AEUniformlyElliptic a alpha)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη : tsupport η.toFun ⊆ Ω) :
    ∀ (f : DerivLp n 2 Ω) (u : H¹(Ω)), IsInteriorWeakFullDivergenceSolution a b c f u →
      alpha * cutoffGradientNorm η u ^ 2 ≤
        cutoffMixedConstant a b η * cutoffGradientNorm η u * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) +
          cutoffDataConstant c η * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) ^ 2 := by
  classical
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let M : ℝ := 2 * (∑ i, ∑ j, ‖a i j‖ * ‖d i‖) + (∑ i, ‖b i‖) * ‖q‖
  let D : ℝ := (‖c‖ + 1) * ‖q‖ ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have halpha : 0 < alpha := ha.1
  intro f u hu
  let u₀ : DerivLp n 2 Ω := wkpBaseCoordinateCLM u
  let du (i : Fin n) : DerivLp n 2 Ω := wkpCoordinateCLM (singleDerivIndex n i) u
  let G : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω) :=
    WithLp.toLp 2 (fun i ↦ q • du i)
  have hGi (i : Fin n) : ‖q • du i‖ ≤ ‖G‖ := PiLp.norm_apply_le G i
  have hGs : ∑ i, ‖q • du i‖ ^ 2 = ‖G‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ G).symm
  let v : H¹₀(Ω) := cutoffH1ToH10 hΩ (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) u
  have hv₀ : baseCoordCLM v = q • (q • u₀) := by
    rw [baseCoordCLM_cutoffH1ToH10]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • u₀ = _
    rw [testFunctionLpTop_mul, lpSMul_top_top_two_assoc]
  have hvd (i : Fin n) : derivCoordCLM i v =
      q • (q • du i) + (q • (d i • u₀) + q • (d i • u₀)) := by
    rw [derivCoordCLM_cutoffH1ToH10, partialSquaredCutoff_smul]
    change testFunctionLpTop (Ω := Ω) (TestFunction.mul η η) • du i + _ = _
    simp only [testFunctionLpTop_mul, ← lpSMul_top_top_two_assoc]
    rfl
  have hpr (i j : Fin n) : ⟪a i j • du j, derivCoordCLM i v⟫_ℝ =
      ⟪a i j • (q • du j), q • du i⟫_ℝ +
        2 * ⟪a i j • (q • du j), d i • u₀⟫_ℝ := by
    rw [hvd, inner_add_right, inner_add_right]
    simp only [← Lp.inner_lpSMul_left q, lpSMul_top_top_two_comm q (a i j)]
    ring
  have hcross (i j : Fin n) :
      |⟪a i j • (q • du j), d i • u₀⟫_ℝ| ≤
        ‖a i j‖ * ‖d i‖ * ‖G‖ * ‖u₀‖ := by
    calc
      _ ≤ ‖a i j‖ * ‖q • du j‖ * ‖d i • u₀‖ := Lp.abs_inner_lpSMul_le _ _ _
      _ ≤ ‖a i j‖ * ‖G‖ * (‖d i‖ * ‖u₀‖) := by gcongr; exacts [hGi j, Lp.norm_smul_le _ _]
      _ = _ := by ring
  have hprincipal :
      alpha * ‖G‖ ^ 2 -
          2 * (∑ i, ∑ j, ‖a i j‖ * ‖d i‖) * ‖G‖ * ‖u₀‖ ≤
        ∑ i, ∑ j, ⟪a i j • du j, derivCoordCLM i v⟫_ℝ := by
    have he := aeUniformlyElliptic_energy_le a ha (fun i ↦ q • du i)
    simp only [real_inner_self_eq_norm_sq, multiplicationCoefficientOperator_apply,
      hGs] at he
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        (neg_le_abs _).trans (hcross i j)
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul] at hc
    simp only [hpr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith
  have hbterm (i : Fin n) : |⟪b i • du i, baseCoordCLM v⟫_ℝ| ≤
      ‖b i‖ * ‖G‖ * (‖q‖ * ‖u₀‖) := by
    rw [hv₀, ← Lp.inner_lpSMul_left, lpSMul_top_top_two_comm]
    exact (Lp.abs_inner_lpSMul_le _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hGi i) (norm_nonneg _))
        (Lp.norm_smul_le _ _) (norm_nonneg _) (by positivity))
  have hb : -(∑ i, ⟪b i • du i, baseCoordCLM v⟫_ℝ) ≤
      (∑ i, ‖b i‖) * ‖q‖ * ‖G‖ * ‖u₀‖ := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans (hbterm i)).trans_eq
      (by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring)
  have hqbase : ‖baseCoordCLM v‖ ≤ ‖q‖ ^ 2 * ‖u₀‖ := by
    rw [hv₀, sq, mul_assoc]
    exact (Lp.norm_smul_le _ _).trans (by gcongr; exact Lp.norm_smul_le _ _)
  have hc : -⟪c • u₀, baseCoordCLM v⟫_ℝ ≤ ‖c‖ * ‖q‖ ^ 2 * ‖u₀‖ ^ 2 :=
    (neg_le_abs _).trans ((Lp.abs_inner_lpSMul_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left hqbase (by positivity)).trans_eq (by ring)))
  have hf : ⟪f, baseCoordCLM v⟫_ℝ ≤ ‖f‖ * ‖q‖ ^ 2 * ‖u₀‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hqbase (norm_nonneg _)).trans_eq (by ring)))
  have hweak := hu.equation v
  change (∑ i, ∑ j, ⟪a i j • du j, derivCoordCLM i v⟫_ℝ) +
    (∑ i, ⟪b i • du i, baseCoordCLM v⟫_ℝ) +
    ⟪c • u₀, baseCoordCLM v⟫_ℝ = ⟪f, baseCoordCLM v⟫_ℝ at hweak
  have he : alpha * ‖G‖ ^ 2 ≤ M * ‖G‖ * ‖u₀‖ +
      ‖c‖ * ‖q‖ ^ 2 * ‖u₀‖ ^ 2 + ‖f‖ * ‖q‖ ^ 2 * ‖u₀‖ := by
    dsimp only [M]
    nlinarith only [hprincipal, hb, hc, hf, hweak]
  let R : ℝ := ‖f‖ + ‖u₀‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have huR : ‖u₀‖ ≤ R := le_add_of_nonneg_left (norm_nonneg f)
  have hfR : ‖f‖ ≤ R := le_add_of_nonneg_right (norm_nonneg u₀)
  have he' : alpha * ‖G‖ ^ 2 ≤ M * ‖G‖ * R + D * R ^ 2 := calc
    _ ≤ M * ‖G‖ * R + ‖c‖ * ‖q‖ ^ 2 * R ^ 2 + R * ‖q‖ ^ 2 * R := he.trans (by gcongr)
    _ = _ := by dsimp only [D]; ring
  exact he'

end WeightedCalderon.Friedrichs
