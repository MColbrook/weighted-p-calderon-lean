module
public import BoundaryHeightProjection
public import BoundaryConformalFirstJet

/-! One actual smooth retraction from an open physical chart window
onto its true boundary face. Actual side geometry proves frontier
membership, and actual frontier geometry proves identity there. It
allows a within-closure smooth boundary field to be extended by normal
constancy on ONE open neighborhood, without selecting incompatible
finite-order bulk extensions.
New proof assembly: Codex AI. Attributed real
chart side/face geometry and smooth inverse calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

 theorem boundaryHeightProjection_contDiff (i : Fin n) :
    ContDiff ℝ ∞ (boundaryHeightProjection i) := by
  have h : ContDiff ℝ ∞ (fun y : Space n => y-(y i) • EuclideanSpace.single i (1 : ℝ)) :=
    contDiff_id.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.smul contDiff_const)
  convert h using 1
  funext y
  unfold boundaryHeightProjection
  congr 1
  ext j
  by_cases hj : j=i <;> simp [PiLp.single_apply,hj]

 def actualBoundaryFaceRetraction
    (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n) (x : Space n) : Space n :=
  e.symm (boundaryHeightProjection i (e x))

 def actualBoundaryFaceWindow
    (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n) : Set (Space n) :=
  e.source ∩ (fun x => boundaryHeightProjection i (e x)) ⁻¹' e.target

 theorem actualBoundaryFaceRetraction_contDiff
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n) :
    ContDiff ℝ ∞ (actualBoundaryFaceRetraction e i) :=
  hei.comp ((boundaryHeightProjection_contDiff i).comp he)

 theorem actualBoundaryFaceWindow_isOpen
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (i : Fin n) :
    IsOpen (actualBoundaryFaceWindow e i) :=
  e.open_source.inter (e.open_target.preimage ((boundaryHeightProjection_contDiff i).continuous.comp he.continuous))

 theorem actualBoundaryFaceRetraction_mapsTo
    (Ω : Set (Space n)) (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n)
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i) :
    MapsTo (actualBoundaryFaceRetraction e i) (actualBoundaryFaceWindow e i)
      (frontier Ω ∩ e.source) := by
  intro x hx
  exact ⟨inverse_chart_face_mem_frontier Ω e i hside _
    ⟨hx.2,boundaryHeightProjection_coordinate i (e x)⟩,e.map_target hx.2⟩

 theorem actualBoundaryFaceRetraction_eq_id_on_frontier
    (Ω : Set (Space n)) (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (i : Fin n)
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i) :
    EqOn (actualBoundaryFaceRetraction e i) id (frontier Ω ∩ e.source) := by
  intro x hx
  have hzero := chart_coordinate_zero_at_frontier Ω e he i hside x hx.2 hx.1
  have hs0 : EuclideanSpace.single i (0 : ℝ)=(0 : Space n) := by
    ext j
    simp [PiLp.single_apply]
  simpa only [actualBoundaryFaceRetraction,boundaryHeightProjection,hzero,
    hs0,sub_zero,id_eq] using e.left_inv hx.2

 theorem actualBoundaryFaceWindow_contains_frontier
    (Ω : Set (Space n)) (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (i : Fin n)
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i) :
    frontier Ω ∩ e.source ⊆ actualBoundaryFaceWindow e i := by
  intro x hx
  have hzero := chart_coordinate_zero_at_frontier Ω e he i hside x hx.2 hx.1
  have hs0 : EuclideanSpace.single i (0 : ℝ)=(0 : Space n) := by
    ext j
    simp [PiLp.single_apply]
  refine ⟨hx.2,?_⟩
  change boundaryHeightProjection i (e x) ∈ e.target
  simpa only [boundaryHeightProjection,hzero,hs0,sub_zero] using e.map_source hx.2

end WeightedCalderon.ConductivityMetric
