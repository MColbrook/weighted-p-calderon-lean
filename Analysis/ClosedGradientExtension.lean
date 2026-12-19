module

public import GradientWindowCompactness
public import Mathlib.Topology.TietzeExtension

/-!
# Genuine continuous Euclidean extensions of closed-set gradient limits

Each actual continuous coordinate on the closed set is extended by the
proved real Tietze theorem. The actual finite Euclidean function is
assembled from those extensions and agrees pointwise on the closed set.
The compact gradient subsequence supplies the closed-set continuous map
when this helper is used; no original gradient regularity is presumed.
Reuse: pinned Apache2.0 Mathlib Tietze extension and coordinate projections.
New finite-vector assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_continuous_vector_extension_of_closed
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {n : ℕ}
    {S : Set X} (hS : IsClosed S) (H : C(S,EuclideanSpace ℝ (Fin n))) :
    ∃ G : X → EuclideanSpace ℝ (Fin n),Continuous G ∧ ∀ x : S,G x=H x := by
  let c (i : Fin n) : C(S,ℝ) :=
    ⟨fun x => H x i,(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp H.continuous⟩
  have hex (i : Fin n) := ContinuousMap.exists_restrict_eq hS (c i)
  choose f hf using hex
  let G (x : X) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => f i x)
  have hG : Continuous G := by fun_prop
  refine ⟨G,hG,?_⟩
  intro x
  apply PiLp.ext
  intro i
  exact congrArg (fun q : C(S,ℝ) => q x) (hf i)


end WeightedCalderon.CriticalRegularity
