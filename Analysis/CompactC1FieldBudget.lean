module

public import BoundaryNormalProjectionError
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex

/-! Genuine uniform C1 field budgets near a compact set.
A larger compact convex ball is CONSTRUCTED from compactness. Continuity
bounds the actual field and its actual Frechet derivative there, and the
real mean-value theorem proves a common linear difference budget on every
unit neighborhood of every point of K. No Lipschitz, derivative-cap or
pointwise modulus certificate is supplied. This is a fixed C1 geometry
budget; it does not prove original gradient closure regularity.
Reuse pinned compactness and mean-value theorem, with attribution.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_C1_field_budget_near_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (hf : ContDiff ℝ 1 f) (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ x∈K,∀ y : E,dist y x≤1 →
      ‖f y‖≤C ∧ ‖f y-f x‖≤C*dist y x := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R0 := max R 0+2
  let S := closedBall (0 : E) R0
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨Cf,hCf⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Cd,hCd⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  let C := max (max Cf Cd) 0+1
  have hC : 0<C := by dsimp only [C];positivity
  have hCfC : Cf≤C := by dsimp only [C];linarith [le_max_left Cf Cd,le_max_left (max Cf Cd) 0]
  have hCdC : Cd≤C := by dsimp only [C];linarith [le_max_right Cf Cd,le_max_left (max Cf Cd) 0]
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  have hxS : x∈S := by
    change dist x 0≤R0
    rw [dist_zero_right]
    exact (hR x hx).trans (by dsimp only [R0];linarith [le_max_left R 0])
  have hyS : y∈S := by
    change dist y 0≤R0
    have hh := dist_triangle y x 0
    have hxx : dist x 0≤R := by simpa only [dist_zero_right,id_eq] using! hR x hx
    dsimp only [R0]
    linarith [le_max_left R 0]
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_hz : z∈S) => hf.differentiable (by norm_num) z)
    hCd (convex_closedBall (0 : E) R0) hxS hyS
  refine ⟨(hCf y hyS).trans hCfC,?_⟩
  calc
    _≤Cd*‖y-x‖ := hd
    _≤C*‖y-x‖ := mul_le_mul_of_nonneg_right hCdC (norm_nonneg _)
    _=C*dist y x := by rw [dist_eq_norm]

end WeightedCalderon.CriticalRegularity
