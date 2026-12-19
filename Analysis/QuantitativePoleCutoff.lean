module
public import Proof.CalderonPatch.GreenPoleScaledJet
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-! One genuine unit bump and its actual affine pole cutoffs have uniform
derivative bounds with the exact r^(-j) factors. No cutoff family or jet bound
is assumed in the existential endpoint. The support proof adapts the attributed
OpenAICalderon GreenPoleScaledJet proof (BSD-3-Clause, immutable pin
606ebcb3305a1780744151f8455e6ab81243e8fc). Mathlib bump/derivative-seminorm
proofs are Apache-2.0. New AI assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def poleCutoff (beta : E → ℝ) (q : E) (r : ℝ) (x : E) : ℝ :=
  beta (r⁻¹ • (x-q))

theorem poleCutoff_contDiff (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta) (q : E) (r : ℝ) :
    ContDiff ℝ ∞ (poleCutoff beta q r) :=
  hb.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem poleCutoff_iteratedFDeriv
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta) (q : E) (r : ℝ) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (poleCutoff beta q r) x =
      (r⁻¹)^j • iteratedFDeriv ℝ j beta (r⁻¹ • (x-q)) := by
  change iteratedFDeriv ℝ j
    (fun z => (fun y => beta (r⁻¹ • y)) (z-q)) x = _
  rw [iteratedFDeriv_comp_sub (f := fun y : E => beta (r⁻¹ • y)) j q x]
  exact congrFun (iteratedFDeriv_comp_const_smul (f := beta) (i := j) r⁻¹
    (hb.of_le (by simp))) (x-q)

theorem poleCutoff_tsupport
    (beta : E → ℝ) (hb : tsupport beta ⊆ closedBall (0 : E) 1)
    (q : E) (r : ℝ) (hr : 0 < r) :
    tsupport (poleCutoff beta q r) ⊆ closedBall q r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra! hnot
  have hdist : r < ‖x-q‖ := by
    simpa [mem_closedBall,dist_eq_norm,not_le] using hnot
  have hv : r⁻¹ • (x-q) ∉ closedBall (0 : E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact not_le.mpr (by
      calc
        1 = r⁻¹*r := (inv_mul_cancel₀ hr.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hr))
  apply hx
  change beta (r⁻¹ • (x-q)) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hv (hb h))

theorem poleCutoff_hasCompactSupport
    (beta : E → ℝ) (hb : tsupport beta ⊆ closedBall (0 : E) 1)
    (q : E) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (poleCutoff beta q r) :=
  (isCompact_closedBall q r).of_isClosed_subset
    (isClosed_tsupport _) (poleCutoff_tsupport beta hb q r hr)

theorem poleCutoff_norm_iteratedFDeriv_le
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta)
    (C : ℝ) (hC : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j beta x‖ ≤ C)
    (q : E) (r : ℝ) (hr : 0 < r) (j : ℕ) (hj : j ≤ 2) (x : E) :
    ‖iteratedFDeriv ℝ j (poleCutoff beta q r) x‖ ≤ C*(r⁻¹)^j := by
  rw [poleCutoff_iteratedFDeriv beta hb q r j x,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) j)]
  exact (mul_le_mul_of_nonneg_left (hC j hj _) (by positivity)).trans_eq (mul_comm _ _)

theorem exists_unit_cutoff_with_uniform_jets :
    ∃ beta : E → ℝ,ContDiff ℝ ∞ beta ∧ HasCompactSupport beta ∧
      tsupport beta ⊆ closedBall (0 : E) 1 ∧
      beta =ᶠ[nhds (0 : E)] (fun _ => (1 : ℝ)) ∧
      ∃ C : ℝ,0 ≤ C ∧ ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j beta x‖ ≤ C := by
  let b : ContDiffBump (0 : E) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨C,hC,hNorm⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff 2
  refine ⟨b,b.contDiff,b.hasCompactSupport,?_,?_,C,hC,hNorm⟩
  · rw [b.tsupport_eq]
  · filter_upwards [ball_mem_nhds (0 : E) b.rIn_pos] with x hx
    exact b.one_of_mem_closedBall (ball_subset_closedBall hx)

end WeightedCalderon.DistributionRegularity
