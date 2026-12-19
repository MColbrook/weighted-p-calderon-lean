module
public import PhysicalProjectedDatum
import Mathlib.Tactic

/-! A fixed compact physical core constructs the actual compact projected datum.
The physical chart and inverse may be nonlinear. A genuine test function equals
one on an open neighborhood of the core, so the resulting scalar and all its
derivatives agree there with the literal own-boundary projected datum.
Codex AI; Mathlib/PDEAtlas cutoffs and calculus reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_test_function_one_near_compact
    {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
      (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen V ∧ K⊆V ∧ ∀ x∈V,ζ.toFun=ᶠ[nhds x] 1 := by
  obtain ⟨B,hB,hKB⟩ := hK.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := n)
  obtain ⟨ζ,hSupport,hOne,hRange,hFirst,hSecond⟩ :=
    hCut (0 : EuclideanSpace ℝ (Fin n)) (B+1) (B+2) (by linarith) (by linarith)
  let V : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (B+1)
  refine ⟨ζ,V,isOpen_ball,?_,?_⟩
  · exact hKB.trans (ball_subset_ball (by linarith))
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hOne y (ball_subset_closedBall hy)

theorem exists_actual_compact_physical_projected_datum
    {m : ℕ}
    (T S : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) :
    ∃ (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (V : Set (EuclideanSpace ℝ (Fin (m+1)))),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ IsOpen V ∧ K⊆V ∧
      ∀ x∈V,F=ᶠ[nhds x]
        (fun y => f0 (S (joinTangentialNormal ((splitTangentialNormal (T y)).1,0)))) := by
  obtain ⟨ζ,V,hV,hKV,hζ⟩ := exists_actual_test_function_one_near_compact K hK
  let F := fun y => ζ y*f0 (S (joinTangentialNormal ((splitTangentialNormal (T y)).1,0)))
  obtain ⟨hF,hFc⟩ := physical_projected_datum_smooth_compact T S hT hS f0 hf0 ζ
  refine ⟨F,V,hF,hFc,hV,hKV,?_⟩
  intro x hx
  filter_upwards [hζ x hx] with y hy
  dsimp [F]
  rw [show ζ y=1 from hy,one_mul]

end WeightedCalderon.CriticalRegularity
