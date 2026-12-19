module

public import WholeVectorObservations
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Completion from the actual tame difference estimate

This is the Banach-valued Cauchy argument used in the Sobolev density proof.
The final metric step follows the elementary completion argument in
PDEAtlas Team's Approximation/Density/Global.lean at the pinned commit,
Apache-2.0; the bounded tame coefficient and continuous observation are
discharged explicitly here.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Filter Set
open scoped Topology

theorem exists_limit_of_tame_differences
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : X →L[ℝ] Z) (δ C : ℝ) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (u : ℕ → X) (v : ℕ → Y) (U : X)
    (hu : Tendsto u atTop (𝓝 U))
    (htame : ∀ j k, ‖v j-v k‖ ≤ C *
      (δ * ‖u j-u k‖ + (‖u j‖+‖u k‖) * ‖J (u j-u k)‖)) :
    ∃ V : Y, Tendsto v atTop (𝓝 V) := by
  obtain ⟨R,hR⟩ := hu.cauchySeq.isBounded_range.exists_norm_le
  have hRp : 0 ≤ R := (norm_nonneg (u 0)).trans (hR _ (mem_range_self 0))
  let M := C * (δ + (2*R)*‖J‖)
  have hM : 0 ≤ M := mul_nonneg hC
    (add_nonneg hδ (mul_nonneg (by positivity) (norm_nonneg J)))
  have hdist (j k : ℕ) : dist (v j) (v k) ≤ M * dist (u j) (u k) := by
    rw [dist_eq_norm,dist_eq_norm]
    calc
      ‖v j-v k‖ ≤ C *
        (δ * ‖u j-u k‖ + (‖u j‖+‖u k‖) * ‖J (u j-u k)‖) := htame j k
      _ ≤ C * (δ * ‖u j-u k‖ + (2*R) * (‖J‖ * ‖u j-u k‖)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add le_rfl
        apply mul_le_mul
        · linarith [hR _ (mem_range_self j), hR _ (mem_range_self k)]
        · exact J.le_opNorm _
        · exact norm_nonneg _
        · positivity
      _ = M * ‖u j-u k‖ := by dsimp only [M]; ring
  have hv : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq
      (ε/(M+1)) (by positivity)
    refine ⟨N,fun j hj k hk => (hdist j k).trans_lt ?_⟩
    calc
      M * dist (u j) (u k) ≤ M * (ε/(M+1)) :=
        mul_le_mul_of_nonneg_left (hN j hj k hk).le hM
      _ < ε := by
        rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
        nlinarith
  exact cauchySeq_tendsto_of_complete hv


end WeightedCalderon.Nonlinear
