module

public import ReflexiveWeakCompactness
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.Reflexivity

/-!
# Actual weak scalar graph limit in a fixed native zero-trace affine class

The supported-core graph is genuinely reflexive at every 1<q<infinity.
Bounded original affine graphs therefore have a true weak ultrafilter
limit retaining that actual zero-trace class. The result is weak graph
compactness only; neither a PDE nor higher integrability of its limit is
supplied. Author: Codex AI; reuse the independently
checked EllipticPDE weak compactness wrapper and PDEAtlas native reflexivity.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open EllipticPdes MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_native_affine_weak_ultrafilter_limit {n : ℕ} {q : ENNReal}
    [Fact (1 ≤ q)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hq : 1 < q) (hqtop : q ≠ ∞)
    (Q : WkpSpaceOn n 1 q Ω) (V : ℕ → WkpSpaceOn n 1 q Ω)
    (htrace : ∀ j, V j - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := q) (Ω := Ω))
    (D : ℝ) (hbound : ∀ j, ‖V j‖ ≤ D) :
    ∃ (W : WkpSpaceOn n 1 q Ω) (U : Ultrafilter ℕ),
      (U : Filter ℕ) ≤ atTop ∧
      W - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := q) (Ω := Ω) ∧
      (∀ ell : StrongDual ℝ (WkpSpaceOn n 1 q Ω),
        Tendsto (fun j => ell (V j)) (U : Filter ℕ) (𝓝 (ell W))) := by
  let X (j : ℕ) : Wkp0SpaceOn n 1 q Ω := ⟨V j - Q, htrace j⟩
  have hnorm j : ‖X j‖ ≤ D + ‖Q‖ := (norm_sub_le (V j) Q).trans (add_le_add (hbound j) le_rfl)
  have hX : Analysis.IsReflexive (Wkp0SpaceOn n 1 q Ω) :=
    Wkp0SpaceOn.surjective_inclusionInDoubleDual hq hqtop
  obtain ⟨Z, _, U, hU, hweak⟩ := ReflexiveWeak.exists_ultrafilter_tendsto_weak
    (l := atTop) hX X (D + ‖Q‖) (Eventually.of_forall hnorm)
  let W : WkpSpaceOn n 1 q Ω := Q + Z.val
  have hWtrace : W - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := q) (Ω := Ω) := by
    have heq : W - Q = Z.val := by dsimp [W]; abel
    rw [heq]
    exact Z.property
  refine ⟨W, U, hU, hWtrace, ?_⟩
  intro ell
  let I : Wkp0SpaceOn n 1 q Ω →L[ℝ] WkpSpaceOn n 1 q Ω :=
    (wkp0SubmoduleOn (n := n) (k := 1) (p := q) (Ω := Ω)).toSubmodule.subtypeL
  have heval := ReflexiveWeak.tendsto_evaluation hweak (ell.comp I)
  have hadd := (tendsto_const_nhds (x := ell Q)).add heval
  have heq (j : ℕ) : ell Q + (ell.comp I) (X j) = ell (V j) := by
    change ell Q + ell (V j - Q) = ell (V j)
    rw [map_sub]
    ring
  change Tendsto (fun j => ell Q + (ell.comp I) (X j)) (U : Filter ℕ)
    (𝓝 (ell Q + (ell.comp I) Z)) at hadd
  have hZ : (ell.comp I) Z = ell Z.val := rfl
  simpa only [heq, hZ, W, map_add] using! hadd


end WeightedCalderon.CriticalRegularity
