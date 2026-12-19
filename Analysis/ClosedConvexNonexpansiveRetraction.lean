module
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! A real closed convex nonempty subset has an ACTUAL nonexpansive retraction.
We choose the true Hilbert distance minimizer from Mathlib and prove the
1-Lipschitz estimate from its genuine variational inequality. This is useful
for globally continuous Holder extension of a local jet, without claiming that
the extended vector field is a scalar derivative.
Codex AI; Mathlib's Hilbert projection theorem
and variational characterization, Apache 2.0, are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set InnerProductSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_nonexpansive_retraction_to_closed_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Set E) (hne : K.Nonempty) (hClosed : IsClosed K) (hConvex : Convex ℝ K) :
    ∃ P : E → E, (∀ x,P x ∈ K) ∧ EqOn P id K ∧ LipschitzWith 1 P := by
  classical
  have hExist := exists_norm_eq_iInf_of_complete_convex hne hClosed.isComplete hConvex
  choose P hPK hMin using hExist
  have hVI (x : E) : ∀ w ∈ K,⟪x-P x,w-P x⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hConvex (hPK x)).mp (hMin x)
  have hLip : LipschitzWith 1 P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    have hx := hVI x (P y) (hPK y)
    have hy := hVI y (P x) (hPK x)
    have he : ⟪x-P x,P y-P x⟫_ℝ+⟪y-P y,P x-P y⟫_ℝ =
        ⟪P x-P y,P x-P y⟫_ℝ-⟪x-y,P x-P y⟫_ℝ := by
      simp only [inner_sub_left,inner_sub_right]
      rw [real_inner_comm (P y) (P x)]
      ring
    have hFirm : ‖P x-P y‖^2 ≤ ⟪x-y,P x-P y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq] at he
      linarith only [hx,hy,he]
    have hCS : ⟪x-y,P x-P y⟫_ℝ ≤ ‖x-y‖*‖P x-P y‖ :=
      real_inner_le_norm _ _
    by_cases hz : ‖P x-P y‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hpos : 0 < ‖P x-P y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith only [hFirm,hCS,hpos]
  refine ⟨P,hPK,?_,hLip⟩
  intro x hx
  have he : ⟪x-P x,x-P x⟫_ℝ ≤ 0 := hVI x x hx
  rw [real_inner_self_eq_norm_sq] at he
  have hn : ‖x-P x‖ = 0 := by nlinarith only [he,norm_nonneg (x-P x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

end WeightedCalderon.CriticalRegularity
