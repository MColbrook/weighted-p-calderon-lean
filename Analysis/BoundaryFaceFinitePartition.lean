module
public import SmoothPhysicalBoundaryCharts
public import BoundaryFaceRetraction
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A genuine finite compact smooth partition on an arbitrary compact
physical boundary set, subordinate to actual smooth boundary-face windows
inside a prescribed open collar. Charts and their smooth inverses, side
identities, finite coverage, true compact supports and sum-one are all
constructed from the source smooth domain. No one-chart restriction or
partition/regularity certificate is inserted. This is geometry for the
later finite gluing of the actual local DN kernels.
New Codex AI assembly. The source-derived flattening
and Mathlib smooth partition-of-unity proofs retain their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions Manifold
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

 theorem exists_actual_boundary_face_finite_partition
    (D : SmoothBoundedDomain (m+1)) (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B⊆frontier (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (hV : IsOpen V) (hBV : B⊆V) :
    ∃ (N : ℕ) (e : Fin N → OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
      (χ : Fin N → 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
      (∀ i,ContDiff ℝ ∞ (e i) ∧ ContDiff ℝ ∞ (e i).symm ∧
        (∀ x∈(e i).source,x∈(D.carrier : Set (Space (m+1))) ↔ 0<e i x (Fin.last m))) ∧
      (∀ i,tsupport (χ i).toFun ⊆ V∩actualBoundaryFaceWindow (e i) (Fin.last m)) ∧
      ∀ x∈B,∑ i,(χ i).toFun x=1 := by
  classical
  have hchart (x : B) := exists_smooth_flattening_chart_of_source_boundary
    D.carrier D.smoothBoundary x.val (hBB x.property)
  choose e hePoint he hei hside hzero hdet hdeti using hchart
  let W (x : B) : Set (Space (m+1)) :=
    (V∩actualBoundaryFaceWindow (e x) (Fin.last m))∩ball x.val 1
  have hWo (x : B) : IsOpen (W x) :=
    (hV.inter (actualBoundaryFaceWindow_isOpen (e x) (he x) (Fin.last m))).inter isOpen_ball
  have hWb (x : B) : Bornology.IsBounded (W x) := isBounded_ball.subset inter_subset_right
  have hxW (x : B) : x.val∈W x := by
    refine ⟨⟨hBV x.property,?_⟩,mem_ball_self zero_lt_one⟩
    exact actualBoundaryFaceWindow_contains_frontier (D.carrier : Set (Space (m+1)))
      (e x) (he x) (Fin.last m) (hside x) ⟨hBB x.property,hePoint x⟩
  have hcover : B⊆⋃ x : B,W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hB.elim_finite_subcover W hWo hcover
  let c : Fin s.card ≃ s := s.equivFin.symm
  let W0 (i : Fin s.card) := W (c i).val
  have hW0o (i : Fin s.card) : IsOpen (W0 i) := hWo _
  have hW0b (i : Fin s.card) : Bornology.IsBounded (W0 i) := hWb _
  have hW0cover : B⊆⋃ i,W0 i := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨c.symm ⟨j,hj⟩,by simpa only [W0,c.apply_symm_apply] using hxj⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,Space (m+1)) hB.isClosed W0 hW0o hW0cover
  let χ (i : Fin s.card) : 𝓓((⊤ : Opens (Space (m+1))),ℝ) :=
    ⟨ρ i,(ρ i).contMDiff.contDiff,
      Metric.isCompact_of_isClosed_isBounded isClosed_closure ((hW0b i).subset (hρ i)),subset_univ _⟩
  refine ⟨s.card,(fun i => e (c i).val),χ,?_,?_,?_⟩
  · intro i
    exact ⟨he _,hei _,hside _⟩
  · intro i x hx
    exact (hρ i hx).1
  · intro x hx
    simpa only [χ,finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx

end WeightedCalderon.GreenSource
