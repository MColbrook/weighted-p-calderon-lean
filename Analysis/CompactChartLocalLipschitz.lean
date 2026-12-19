module
public import SupportedHolderPatch
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! Actual uniform local chart geometry on a fixed compact core.
The compact/open separation and a genuine C1 map determine all constants
before every centre and radius.  Mathlib's proved compact-convex C1
Lipschitz theorem is reused; no Lipschitz budget is assumed.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_compact_chart_local_lipschitz
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : EuclideanSpace ℝ (Fin n) → F) (hT : ContDiff ℝ 1 T)
    (K U : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r0 C : ℝ, 0<r0 ∧ 1≤C ∧
      ∀ x∈K, ∀ y∈closedBall x r0,
        y∈U ∧ dist (T y) (T x)≤C*dist y x := by
  obtain ⟨d,hd,hRoom⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨B,hB,hKB⟩ := hK.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨L,hL⟩ := hT.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (B+1))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (B+1))
  let r0 : ℝ := min (d/2) 1
  let C : ℝ := (L : ℝ)+1
  have hr0 : 0<r0 := by dsimp [r0]; positivity
  have hC : 1≤C := by dsimp [C]; exact le_add_of_nonneg_left L.coe_nonneg
  refine ⟨r0,C,hr0,hC,?_⟩
  intro x hx y hy
  have hyDist : dist y x≤r0 := mem_closedBall.mp hy
  have hr0d : r0<d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr01 : r0≤1 := min_le_right _ _
  have hyU : y∈U := hRoom (mem_thickening_iff.mpr ⟨x,hx,hyDist.trans_lt hr0d⟩)
  have hxB : dist x (0 : EuclideanSpace ℝ (Fin n))<B := mem_ball.mp (hKB hx)
  have hxBig : x∈closedBall (0 : EuclideanSpace ℝ (Fin n)) (B+1) := by
    rw [mem_closedBall]; linarith
  have hyBig : y∈closedBall (0 : EuclideanSpace ℝ (Fin n)) (B+1) := by
    rw [mem_closedBall]
    calc
      dist y 0 ≤ dist y x+dist x 0 := dist_triangle _ _ _
      _ ≤ B+1 := by linarith
  have hh := hL.dist_le_mul y hyBig x hxBig
  refine ⟨hyU,hh.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [L.coe_nonneg]) dist_nonneg

end WeightedCalderon.CriticalRegularity
