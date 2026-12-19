module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PDE.Spaces.Holder.On

/-! Genuine joint continuity and parameter derivatives for actual bounded
function-valued linear images of a smooth Banach family. The evaluation
map is used with its real supremum norm; continuity in BOTH variables is
proved, rather than inferred from separate continuity.
This lemma makes no joint differentiability assertion in the spatial slot.
Codex AI; Mathlib/PDEAtlas Apache-2.0 evaluation
and Holder-forgetting operators are reused with attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.Parametric

open Set
open scoped ContDiff BoundedContinuousFunction

set_option autoImplicit false

variable {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem boundedFamily_joint_continuousOn (Q : Set E)
    (T : F →L[ℝ] (X →ᵇ G)) (u : E → F) (hu : ContDiffOn ℝ ∞ u Q) :
    ContinuousOn (fun z : X × E => T (u z.2) z.1) (univ ×ˢ Q) := by
  have hc : ContinuousOn (fun z : X × E => T (u z.2)) (univ ×ˢ Q) :=
    (T.continuous.comp_continuousOn hu.continuousOn).comp continuousOn_snd
      (fun z hz => hz.2)
  exact hc.eval continuousOn_fst

theorem boundedFamily_point_contDiffOn (Q : Set E)
    (T : F →L[ℝ] (X →ᵇ G)) (u : E → F) (hu : ContDiffOn ℝ ∞ u Q) (x : X) :
    ContDiffOn ℝ ∞ (fun y => T (u y) x) Q :=
  ((BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp T).contDiff.comp_contDiffOn hu

theorem boundedFamily_point_hasFDerivAt
    (T : F →L[ℝ] (X →ᵇ G)) (u : E → F) (u' : E →L[ℝ] F) (y : E)
    (hu : HasFDerivAt u u' y) (x : X) :
    HasFDerivAt (fun z => T (u z) x)
      (((BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp T).comp u') y :=
  (((BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp T).hasFDerivAt.comp y hu)

theorem boundedFamily_point_norm_le
    (T : F →L[ℝ] (X →ᵇ G)) (u : E → F) (y : E) (x : X) :
    ‖T (u y) x‖ ≤ ‖T‖ * ‖u y‖ :=
  ((T (u y)).norm_coe_le_norm x).trans (T.le_opNorm (u y))

theorem holderFamily_joint_continuousOn
    {Y : Type*} [MetricSpace Y] (η : HolderSpace.Exponent) (Q : Set E)
    (T : F →L[ℝ] HolderSpace.C0GammaOn Y η) (u : E → F)
    (hu : ContDiffOn ℝ ∞ u Q) :
    ContinuousOn (fun z : Y × E => T (u z.2) z.1) (univ ×ˢ Q) := by
  exact boundedFamily_joint_continuousOn Q
    (HolderSpace.C0GammaOn.toBoundedContinuousFunctionCLM.comp T) u hu

end WeightedCalderon.Parametric
end
