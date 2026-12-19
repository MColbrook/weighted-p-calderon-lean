module

public import DefiningFunctionJetBudgets
public import CappedWeakMaximum

/-!
# Genuine fixed-window budgets uniform over every nearby boundary center

All fields of the geometric output below are CONSTRUCTED from the actual
source smooth bounded domain, smooth datum/log-weight and selected boundary
point.  Compactness gives real uniform signed datum jet budgets.  A smaller
actual radius works for every boundary center in one fixed window.  No
capped parameter, unknown, solution bound or barrier/PDE certificate is an
input to the source constructor.  Actual weak comparison supplies the
later size estimate.
Author: Codex AI.  Reuse: proved actual defining-window
and jet-budget constructions, Mathlib compact norm bounds and metric balls.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric WeightedCalderon.WeakProblem
open scoped Topology ContDiff InnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

structure BoundarySizeGeometry (D : SmoothBoundedDomain n) (f b : Space n → ℝ) (P : Space n) where
  rho : Space n → ℝ
  window : Set (Space n)
  radius : ℝ
  floor : ℝ
  gradBudget : ℝ
  hessBudget : ℝ
  weightBudget : ℝ
  datumGradBudget : ℝ
  datumHessBudget : ℝ
  valueBudget : ℝ
  scalarMaximum : ℝ
  lip : ℝ≥0
  rho_smooth : ContDiff ℝ ∞ rho
  radius_pos : 0 < radius
  floor_pos : 0 < floor
  gradBudget_nonneg : 0 ≤ gradBudget
  hessBudget_nonneg : 0 ≤ hessBudget
  weightBudget_nonneg : 0 ≤ weightBudget
  datumGradBudget_nonneg : 0 ≤ datumGradBudget
  datumHessBudget_nonneg : 0 ≤ datumHessBudget
  scalarMaximum_one_le : 1 ≤ scalarMaximum
  rho_lipschitz : LipschitzWith lip rho
  inward : ∀ x ∈ window ∩ (D.carrier : Set (Space n)),0 ≤ rho x
  zero_boundary : ∀ x ∈ window ∩ frontier (D.carrier : Set (Space n)),rho x=0
  datum_bound : ∀ x ∈ closure (D.carrier : Set (Space n)),|f x| ≤ scalarMaximum
  centers : ∀ Q ∈ frontier (D.carrier : Set (Space n)) ∩ ball P radius,
    rho Q=0 ∧ closedBall Q (2*radius) ⊆ window ∧
      ∀ x ∈ closedBall Q radius,
        ‖gradient f x‖ ≤ datumGradBudget ∧ ‖fderiv ℝ (gradient f) x‖ ≤ datumHessBudget ∧
        ‖gradient (fun y => -f y) x‖ ≤ datumGradBudget ∧
        ‖fderiv ℝ (gradient (fun y => -f y)) x‖ ≤ datumHessBudget ∧
        ‖gradient rho x‖ ≤ gradBudget ∧ floor ≤ ‖gradient rho x‖^2 ∧
        ‖fderiv ℝ (gradient rho) x‖ ≤ hessBudget ∧ ‖gradient b x‖ ≤ weightBudget ∧ rho x ≤ valueBudget

theorem exists_actual_boundary_size_geometry
    (D : SmoothBoundedDomain n) (f b : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (P : Space n) (hP : P ∈ frontier (D.carrier : Set (Space n))) :
    Nonempty (BoundarySizeGeometry D f b P) := by
  obtain ⟨ρ,O,hρ,hρc,hO,hPO,hρP,hreg,hset,hZero⟩ := exists_actual_smooth_inward_defining_window D P hP
  obtain ⟨R0,c,R,G,d0,K,hR0,hc,hR,hG,hd0,hWindow,hLip,_,hρJets⟩ :=
    exists_actual_defining_function_jet_budgets ρ hρ hρc P hρP hreg O hO hPO
  let r := R0/8
  have hr : 0 < r := div_pos hR0 (by norm_num)
  have hgf : ContDiff ℝ 1 (gradient f) := gradient_contDiff_one_of_two f (hf.of_le (by simp))
  have hgfn : ContDiff ℝ 1 (gradient (fun y => -f y)) :=
    gradient_contDiff_one_of_two (fun y => -f y) (hf.neg.of_le (by simp))
  have hgb : ContDiff ℝ 1 (gradient b) := gradient_contDiff_one_of_two b (hb.of_le (by simp))
  obtain ⟨Df,hDf⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn hgf.continuous.continuousOn
  obtain ⟨Dfn,hDfn⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn hgfn.continuous.continuousOn
  obtain ⟨Ff,hFf⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn
    (hgf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨Ffn,hFfn⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn
    (hgfn.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨Bw,hBw⟩ := (isCompact_closedBall P R0).exists_bound_of_continuousOn hgb.continuous.continuousOn
  obtain ⟨Mf,hMf⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  let Da := max 0 (max Df Dfn)
  let Fa := max 0 (max Ff Ffn)
  let B0 := max 0 Bw
  let M := max 1 Mf
  have hCentersBall (Q : Space n) (hQ : Q ∈ ball P r) :
      closedBall Q (2*r) ⊆ closedBall P R0 := by
    intro x hx
    apply mem_closedBall.mpr
    have hxQ := mem_closedBall.mp hx
    have hQP : dist Q P < r := hQ
    have hh := dist_triangle x Q P
    dsimp only [r] at hQP hxQ
    linarith
  refine ⟨{
    rho := ρ, window := O, radius := r, floor := c, gradBudget := R, hessBudget := G,
    weightBudget := B0, datumGradBudget := Da, datumHessBudget := Fa, valueBudget := d0,
    scalarMaximum := M, lip := K, rho_smooth := hρ, radius_pos := hr, floor_pos := hc,
    gradBudget_nonneg := hR, hessBudget_nonneg := hG, weightBudget_nonneg := le_max_left _ _,
    datumGradBudget_nonneg := le_max_left _ _, datumHessBudget_nonneg := le_max_left _ _,
    scalarMaximum_one_le := le_max_left _ _, rho_lipschitz := hLip,
    inward := ?_, zero_boundary := hZero, datum_bound := ?_, centers := ?_ }⟩
  · intro x hx
    have hh : 0 < ρ x := (show x ∈ O ∩ {y | 0 < ρ y} from hset ▸ hx).2
    exact hh.le
  · intro x hx
    have hh : |f x| ≤ Mf := by simpa only [Real.norm_eq_abs] using hMf x hx
    exact hh.trans (le_max_right _ _)
  · intro Q hQ
    have hLarge : closedBall Q (2*r) ⊆ closedBall P R0 := hCentersBall Q hQ.2
    have hQlarge : Q ∈ closedBall P R0 := hLarge (mem_closedBall_self (by positivity))
    refine ⟨hZero Q ⟨hWindow hQlarge,hQ.1⟩,hLarge.trans hWindow,?_⟩
    intro x hx
    have hxLarge : x ∈ closedBall P R0 :=
      hLarge (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx)
    rcases hρJets x hxLarge with ⟨hfloor,hGrad,hHess,hVal⟩
    exact ⟨(hDf x hxLarge).trans ((le_max_left Df Dfn).trans (le_max_right 0 _)),
      (hFf x hxLarge).trans ((le_max_left Ff Ffn).trans (le_max_right 0 _)),
      (hDfn x hxLarge).trans ((le_max_right Df Dfn).trans (le_max_right 0 _)),
      (hFfn x hxLarge).trans ((le_max_right Ff Ffn).trans (le_max_right 0 _)),
      hGrad,hfloor,hHess,(hBw x hxLarge).trans (le_max_right 0 _),hVal⟩

end WeightedCalderon.CriticalRegularity
