module

public import SmoothDefiningFunctionWindow

/-!
# Actual fixed-geometry inward gradient floor and finite derivative budgets

A true smooth compact inward defining function with nonzero gradient at
the boundary point gives one genuine compact ball, positive gradient
floor, finite first/second derivative budgets and an actual global
Lipschitz constant.  The constants are selected from the geometry before
any capped PDE parameters, unknown or source.  Actual scalar distance
control is proved from the genuine Lipschitz inequality and r(P)=0.
Author: Codex AI.  Reuse: Mathlib compactness and
smooth compact-function Lipschitz theorem, Riesz calculus, actual inward
defining-function construction in the preceding source.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem exists_actual_defining_function_jet_budgets
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (P : EuclideanSpace ℝ (Fin n)) (hr0 : r P=0) (hreg : gradient r P ≠ 0)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O) (hPO : P ∈ O) :
    ∃ (R0 c R G d0 : ℝ) (K : ℝ≥0),
      0 < R0 ∧ 0 < c ∧ 0 ≤ R ∧ 0 ≤ G ∧ 0 ≤ d0 ∧
      closedBall P R0 ⊆ O ∧ LipschitzWith K r ∧
      (∀ x, |r x| ≤ (K : ℝ)*dist x P) ∧
      ∀ x ∈ closedBall P R0,
        c ≤ ‖gradient r x‖^2 ∧ ‖gradient r x‖ ≤ R ∧
          ‖fderiv ℝ (gradient r) x‖ ≤ G ∧ r x ≤ d0 := by
  have hgrad : ContDiff ℝ 1 (gradient r) := gradient_contDiff_one_of_two r (hr.of_le (by simp))
  have hnorm : Continuous (fun x => ‖gradient r x‖) := hgrad.continuous.norm
  let a := ‖gradient r P‖/2
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hreg) (by norm_num)
  have hopen : IsOpen (O ∩ {x | a < ‖gradient r x‖}) := hO.inter (isOpen_lt continuous_const hnorm)
  have hmem : P ∈ O ∩ {x | a < ‖gradient r x‖} := ⟨hPO,by change a < ‖gradient r P‖;dsimp only [a];linarith [norm_pos_iff.mpr hreg]⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen P hmem
  let R0 := δ/2
  have hR0 : 0 < R0 := div_pos hδ (by norm_num)
  have hsub : closedBall P R0 ⊆ O ∩ {x | a < ‖gradient r x‖} := by
    intro x hx
    apply hball
    change dist x P < δ
    exact (mem_closedBall.mp hx).trans_lt (by dsimp only [R0];linarith)
  obtain ⟨R,hR⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn hgrad.continuous.continuousOn
  have hD : Continuous (fderiv ℝ (gradient r)) := hgrad.continuous_fderiv (by norm_num)
  obtain ⟨G,hG⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hrc hr (by simp)
  have hdist (x : EuclideanSpace ℝ (Fin n)) : |r x| ≤ (K : ℝ)*dist x P := by
    have hh := hK.dist_le_mul x P
    simpa only [Real.dist_eq,hr0,sub_zero] using hh
  refine ⟨R0,a^2,max 0 R,max 0 G,(K : ℝ)*R0,K,hR0,sq_pos_of_pos ha,
    le_max_left _ _,le_max_left _ _,mul_nonneg K.coe_nonneg hR0.le,
    fun x hx => (hsub hx).1,hK,hdist,?_⟩
  intro x hx
  have haStrict : a < ‖gradient r x‖ := (hsub hx).2
  have haBound : a ≤ ‖gradient r x‖ := haStrict.le
  refine ⟨pow_le_pow_left₀ ha.le haBound 2,(hR x hx).trans (le_max_right _ _),
    (hG x hx).trans (le_max_right _ _),?_⟩
  exact (le_abs_self _).trans ((hdist x).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg))

end WeightedCalderon.CriticalRegularity
