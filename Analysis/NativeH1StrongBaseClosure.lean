module

public import ReflexiveWeakCompactness
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Reflexivity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Actual bounded native H1 graphs with a true strong L2 base limit

Genuine reflexivity of the closed Sobolev graph constructs an actual
weak ultrafilter limit with its true norm budget. Evaluating the actual
base-coordinate/inner-product continuous linear functional identifies
its base with the given genuine strong L2 limit. No limiting H1 graph,
weak derivative or closure certificate is supplied.
Reuse: pinned PDEAtlas actual graph reflexivity and independently checked
EllipticPDE weak compactness, with Mathlib L2 Hilbert nondegeneracy.
New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open EllipticPdes MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_native_H1_graph_of_bounded_strong_base_limit {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : ℕ → WkpSpaceOn n 1 2 Ω) (B : ℝ) (hBound : ∀ j,‖U j‖ ≤ B)
    (G : DerivLp n 2 Ω)
    (hStrong : Tendsto (fun j => wkpBaseCoordinateCLM (U j)) atTop (𝓝 G)) :
    ∃ W : WkpSpaceOn n 1 2 Ω,wkpBaseCoordinateCLM W=G ∧ ‖W‖ ≤ B := by
  have hX : Analysis.IsReflexive (WkpSpaceOn n 1 2 Ω) :=
    WkpSpaceOn.surjective_inclusionInDoubleDual (by norm_num : (1 : ENNReal) < 2) (by norm_num)
  obtain ⟨W,hWnorm,F,hF,hWeak⟩ := ReflexiveWeak.exists_ultrafilter_tendsto_weak (l := atTop) hX U B
    (Eventually.of_forall hBound)
  let d : DerivLp n 2 Ω := wkpBaseCoordinateCLM W-G
  let ell : StrongDual ℝ (WkpSpaceOn n 1 2 Ω) := (innerSL ℝ d).comp wkpBaseCoordinateCLM
  have hw := ReflexiveWeak.tendsto_evaluation hWeak ell
  change Tendsto (fun j => ⟪d,wkpBaseCoordinateCLM (U j)⟫_ℝ) (F : Filter ℕ)
    (𝓝 ⟪d,wkpBaseCoordinateCLM W⟫_ℝ) at hw
  have hs : Tendsto (fun j => ⟪d,wkpBaseCoordinateCLM (U j)⟫_ℝ) atTop (𝓝 ⟪d,G⟫_ℝ) :=
    (innerSL ℝ d).continuous.continuousAt.tendsto.comp hStrong
  have heq : ⟪d,wkpBaseCoordinateCLM W⟫_ℝ=⟪d,G⟫_ℝ :=
    tendsto_nhds_unique hw (hs.mono_left hF)
  have hd0 : ⟪d,d⟫_ℝ=0 := by
    change ⟪d,wkpBaseCoordinateCLM W-G⟫_ℝ=0
    rw [inner_sub_right,heq,sub_self]
  have hbase : wkpBaseCoordinateCLM W=G := sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
  exact ⟨W,hbase,hWnorm⟩


end WeightedCalderon.CriticalRegularity
