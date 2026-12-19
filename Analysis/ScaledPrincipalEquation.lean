module

public import ScaledH1Estimate
public import PDE.Elliptic.Variational.InteriorLowerOrder

/-!
# Actual scaled full equation to its normalized principal equation

This rewrites the genuine H1/H10 weak integral equation, moving the drift
and potential to an actual L2 forcing and dividing by h². Its norm bound
uses the proved scale h on the gradient. No desired regularity statement
is included as a hypothesis. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def normalizedPrincipalForcing (h : ℝ) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) : DerivLp n 2 Ω :=
  (h ^ 2)⁻¹ • (f - interiorLowerOrderOperator b c u)

theorem normalized_principal_equation
    (h : ℝ) (hh : h ≠ 0) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω) (f : DerivLp n 2 Ω) (u : H¹(Ω))
    (hu : IsInteriorWeakFullDivergenceSolution (fun i j ↦ h ^ 2 • a i j) b c f u) :
    IsInteriorWeakDivergenceSolution a (normalizedPrincipalForcing h b c f u) u := by
  have hp := (isInteriorWeakFullDivergenceSolution_iff _ b c f u).mp hu
  refine ⟨hu.1, fun v ↦ ?_⟩
  have hv := hp.2 v
  change (∑ i : Fin n, ∑ j : Fin n,
    inner ℝ ((h ^ 2 • a i j) • wkpCoordinateCLM (singleDerivIndex n j) u) (derivCoordCLM i v)) =
      inner ℝ (f - interiorLowerOrderOperator b c u) (baseCoordCLM v) at hv
  simp only [MeasureTheory.Lp.smul_assoc, real_inner_smul_left, ← Finset.mul_sum] at hv
  change (∑ i : Fin n, ∑ j : Fin n,
    inner ℝ (a i j • wkpCoordinateCLM (singleDerivIndex n j) u) (derivCoordCLM i v)) =
      inner ℝ ((h ^ 2)⁻¹ • (f - interiorLowerOrderOperator b c u)) (baseCoordCLM v)
  rw [real_inner_smul_left]
  calc
    _ = (h ^ 2)⁻¹ * (h ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (a i j • wkpCoordinateCLM (singleDerivIndex n j) u) (derivCoordCLM i v)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh), one_mul]
    _ = _ := congrArg (fun z : ℝ ↦ (h ^ 2)⁻¹ * z) hv

theorem norm_normalizedPrincipalForcing_le
    (h : ℝ) (hh : 0 < h) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : H¹(Ω))
    (B C F M N : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ i, ‖b i‖ ≤ h * B) (hc : ‖c‖ ≤ C) (hf : ‖f‖ ≤ F)
    (hu : h * ‖u‖ ≤ M) (hu0 : ‖wkpBaseCoordinateCLM u‖ ≤ N) :
    ‖normalizedPrincipalForcing h b c f u‖ ≤ (F + n * B * M + C * N) / h ^ 2 := by
  have hdu (i : Fin n) : ‖wkpCoordinateCLM (singleDerivIndex n i) u‖ ≤ M / h :=
    (wkpCoordinateCLM_norm_le _ _).trans ((le_div_iff₀ hh).mpr (by nlinarith only [hu]))
  have hterm (i : Fin n) : ‖b i • wkpCoordinateCLM (singleDerivIndex n i) u‖ ≤ B * M := by
    calc
      _ ≤ ‖b i‖ * ‖wkpCoordinateCLM (singleDerivIndex n i) u‖ := Lp.norm_smul_le _ _
      _ ≤ (h * B) * (M / h) := mul_le_mul (hb i) (hdu i) (norm_nonneg _) (mul_nonneg hh.le hB)
      _ = _ := by field_simp [hh.ne'] <;> ring
  have hpotential : ‖c • wkpBaseCoordinateCLM u‖ ≤ C * N :=
    (Lp.norm_smul_le _ _).trans (mul_le_mul hc hu0 (norm_nonneg _) hC)
  have hlower : ‖interiorLowerOrderOperator b c u‖ ≤ n * B * M + C * N := by
    rw [interiorLowerOrderOperator_apply]
    calc
      _ ≤ ‖∑ i : Fin n, b i • wkpCoordinateCLM (singleDerivIndex n i) u‖ + ‖c • wkpBaseCoordinateCLM u‖ := norm_add_le _ _
      _ ≤ (∑ _i : Fin n, B * M) + C * N :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)) hpotential
      _ = _ := by simp; ring
  have hright : ‖f - interiorLowerOrderOperator b c u‖ ≤ F + n * B * M + C * N :=
    (norm_sub_le _ _).trans (by linarith)
  unfold normalizedPrincipalForcing
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hh 2))]
  calc
    _ ≤ (h ^ 2)⁻¹ * (F + n * B * M + C * N) :=
      mul_le_mul_of_nonneg_left hright (inv_nonneg.mpr (sq_nonneg h))
    _ = _ := by ring

end WeightedCalderon.Friedrichs
