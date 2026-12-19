module

public import PDE.Analysis.MeasureTheory.Lp.EuclideanCoordinates
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Genuine vector Lq membership and norm from scalar components

The actual vector Lq class is assembled from the scalar classes. Its a.e.
representative is proved to be the original vector function, and finite
Cauchy-Schwarz controls its squared norm by n times the component square
sum. No measurability or vector-membership certificate is supplied beyond
the actual scalar component memberships.
Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, euclideanTuple; Mathlib finite
Cauchy-Schwarz and Lp constructors. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem euclidean_memLp_and_norm_sq_of_components {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} {q : ENNReal} [Fact (1 ≤ q)]
    (f : α → EuclideanSpace ℝ (Fin n))
    (hmem : ∀ i : Fin n, MemLp (fun x => f x i) q μ) :
    MemLp f q μ ∧ (eLpNorm f q μ).toReal ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (eLpNorm (fun x => f x i) q μ).toReal ^ 2) := by
  classical
  let c (i : Fin n) : Lp ℝ q μ := (hmem i).toLp (fun x => f x i)
  let U := Lp.euclideanTuple c
  have hc (i : Fin n) : (c i : α → ℝ) =ᵐ[μ] fun x => f x i := (hmem i).coeFn_toLp
  have hU : (U : α → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] f := by
    filter_upwards [Lp.euclideanTuple_apply_ae c, ae_all_iff.mpr hc] with x hx hcx
    exact PiLp.ext fun i => (hx i).trans (hcx i)
  have hMem := MemLp.ae_eq hU (Lp.memLp U)
  have hnorm : ‖U‖ = (eLpNorm f q μ).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hU)
  have hsum : (∑ i : Fin n, ‖c i‖) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, ‖c i‖ ^ 2) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => ‖c i‖) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm] using hh
  have hsq := pow_le_pow_left₀ (norm_nonneg U) (Lp.norm_euclideanTuple_le c) 2
  refine ⟨hMem, ?_⟩
  rw [← hnorm]
  simpa only [c, Lp.norm_toLp] using hsq.trans hsum


end WeightedCalderon.CriticalRegularity
