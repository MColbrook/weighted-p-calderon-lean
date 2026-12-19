module
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
/-! Actual finite compact smooth scalar partition on a given finite bounded open
cover of a genuine compact Euclidean set. Reuses pinned Mathlib smooth partition
construction and the finite-source packaging proof from BoundaryFaceFinitePartition
by earlier Codex AI. New general assembly Codex AI.
No partition certificate or one-chart restriction is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem exists_actual_finite_compact_smooth_partition
    {n : ℕ} {I : Type*} [Fintype I]
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (U : I → Set (EuclideanSpace ℝ (Fin n)))
    (hU : ∀ i,IsOpen (U i)) (hUb : ∀ i,Bornology.IsBounded (U i))
    (hCover : K⊆⋃ i,U i) :
    ∃ χ : I → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i,ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i)⊆U i) ∧
      ∀ x∈K,∑ i,χ i x=1 := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,EuclideanSpace ℝ (Fin n)) hK.isClosed U hU hCover
  refine ⟨fun i => ρ i,?_,?_⟩
  · intro i
    exact ⟨(ρ i).contMDiff.contDiff,
      Metric.isCompact_of_isClosed_isBounded isClosed_closure ((hUb i).subset (hρ i)),
      hρ i⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx

end WeightedCalderon.CriticalRegularity
