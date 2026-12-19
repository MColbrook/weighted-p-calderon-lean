module
public import PDE.Spaces.Holder.On
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic

/-! Holder control of TRUE operator-norm point evaluation of a bounded
Holder-valued linear map. This works for an arbitrary Banach source,
including an infinite-dimensional L2 image closure. Uniform norm control
is proved before asserting strong continuity; separate continuity is
not substituted for operator-norm continuity. Reuse: pinned PDEAtlas
Holder Banach norm/evaluation and Mathlib Holder/CLM inequalities,
Apache-2.0. New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X E : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {γ : HolderSpace.Exponent}

 def holderImageEvaluation (T : E →L[ℝ] HolderSpace.C0GammaOn X γ) (x : X) : E →L[ℝ] ℝ :=
  (HolderSpace.C0GammaOn.evalCLM x).comp T

 theorem holderImageEvaluation_dist_le (T : E →L[ℝ] HolderSpace.C0GammaOn X γ) (x y : X) :
    dist (holderImageEvaluation T x) (holderImageEvaluation T y) ≤
      ‖T‖*dist x y^((γ : ℝ≥0) : ℝ) := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖T v x-T v y‖ ≤ _
  calc
    _ = dist (T v x) (T v y) := (dist_eq_norm _ _).symm
    _ ≤ (T v).holderSeminorm*dist x y^((γ : ℝ≥0) : ℝ) := (T v).holderWith.dist_le x y
    _ ≤ ‖T v‖*dist x y^((γ : ℝ≥0) : ℝ) := by gcongr;exact (T v).holderSeminorm_le_norm
    _ ≤ (‖T‖*‖v‖)*dist x y^((γ : ℝ≥0) : ℝ) := by gcongr;exact T.le_opNorm v
    _ = _ := by ring

 theorem holderImageEvaluation_holder (T : E →L[ℝ] HolderSpace.C0GammaOn X γ) :
    HolderWith ‖T‖₊ (γ : ℝ≥0) (holderImageEvaluation T) := by
  intro x y
  have h := holderImageEvaluation_dist_le T x y
  rw [edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
    ← ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h

 theorem holderImageEvaluation_continuous (T : E →L[ℝ] HolderSpace.C0GammaOn X γ) :
    Continuous (holderImageEvaluation T) :=
  (holderImageEvaluation_holder T).continuous γ.pos

end WeightedCalderon.GreenSource
