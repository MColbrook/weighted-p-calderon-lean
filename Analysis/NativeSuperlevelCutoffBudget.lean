module

public import NativeBoundedSuperlevelDecay
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-!
# Uniform actual cutoff budgets for the measure iteration

An actual smooth cutoff between zero and one has genuine native L-infinity
norm at most one. Coordinate derivative bounds and a state-level height at
most one bound the complete positive-part Sobolev budget by an explicit
quadratic derivative term plus the actual bounded forcing term. Nothing
is discarded at positive forcing.
Author: Codex AI; reuse Mathlib native Lp norm bounds
and PDEAtlas's actual cutoff derivative construction.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem native_cutoff_top_norm_le_one {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n V)]
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ∀ x, 0 ≤ η.toFun x ∧ η.toFun x ≤ 1) :
    ‖testFunctionLpTop (Ω := V) η‖ ≤ 1 := by
  apply Lp.norm_top_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1)
  filter_upwards [testFunctionLpTop_apply_ae (Ω := V) η] with x hx
  rw [hx,Real.norm_eq_abs,abs_of_nonneg (hη x).1]
  exact (hη x).2

theorem nativeSuperlevelCutoffBudget_le_coarse {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α Λ M H k D : ℝ} (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hk : k ≤ H) (hheight : H-k ≤ 1)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ‖testFunctionLpTop (Ω := V) η‖ ≤ 1)
    (hd : ∀ i, ‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D) :
    nativeSuperlevelCutoffBudget (V := V) α Λ M H k η ≤
      (8*((n : ℝ)*n*Λ)^2+2*α^2*n)*D^2+4*α*M := by
  have hsum : (∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖) ≤
      (n : ℝ)*n*Λ*D := (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun _ _ =>
        mul_le_mul_of_nonneg_left (hd i) hΛ))).trans_eq (by
          simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
          ring)
  have hs0 : 0 ≤ (∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg hΛ (norm_nonneg _)))
  have hsq := pow_le_pow_left₀ hs0 hsum 2
  have hdsq : (∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2) ≤ (n : ℝ)*D^2 :=
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd i) 2)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have hbase : 8*(∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
      2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2 ≤
      (8*((n : ℝ)*n*Λ)^2+2*α^2*n)*D^2 := by
    nlinarith only [hsq,mul_le_mul_of_nonneg_left hdsq (by positivity : 0 ≤ 2*α^2)]
  have hco : 0 ≤ (8*((n : ℝ)*n*Λ)^2+2*α^2*n)*D^2 := by positivity
  have hheightsq : (H-k)^2 ≤ 1 := by nlinarith only [sub_nonneg.mpr hk,hheight]
  have hbase0 : 0 ≤ 8*(∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
      2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2 := by positivity
  have hfirst := mul_le_mul hbase hheightsq (sq_nonneg (H-k)) hco
  have hηsq : ‖testFunctionLpTop (Ω := V) η‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hη 2
  have hf0 : 0 ≤ 4*α*M := by positivity
  have hf := mul_le_mul_of_nonneg_left
    (mul_le_mul hηsq hheight (sub_nonneg.mpr hk) (by norm_num : (0 : ℝ) ≤ 1)) hf0
  dsimp only [nativeSuperlevelCutoffBudget]
  nlinarith only [hfirst,hf]


end WeightedCalderon.CriticalRegularity
