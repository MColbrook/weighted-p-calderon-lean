module
public import SourceNormalIntervalBoundary
public import ActualSourceNormalEnlargement
public import GeometricBoundary
import Mathlib.Tactic

/-! Actual physical enlarged domain AND its genuine smooth exterior strip,
from only the source D/global smooth SPD metric/prescribed boundary room.
The exterior may have several components. Its actual closure, two boundary
faces and a genuine finite smooth trace/extension atlas are constructed.
No exterior Sobolev space, partial-zero trace, Poincare, energy/Green comparison
or isometry is assumed or claimed. Codex AI; attributed
source normal geometry, smooth boundary and atlas construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_smooth_normal_exterior
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ)
      (Dhat : SmoothBoundedDomain (m+1))
      (O : TopologicalSpace.Opens (X (m+1))),
      0<r ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r F ∧
      let E := sourceBoundarySharedNormalEndpoint (A := B) F g
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ
      IsOpen (E '' V) ∧ E '' V⊆U ∧
      (∀ q∈V,(E q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
        ‖q.2 • sourceBoundaryMetricNormal (A := B) g q.1‖<r) ∧
      ∃ H : V ≃ₜ (E '' V),
        (∀ q,(H q : X (m+1))=E (q : frontier (D.carrier : Set (X (m+1))) × ℝ)) ∧
        (Dhat.carrier : Set (X (m+1))) =
          (D.carrier : Set (X (m+1))) ∪
            E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
              Ioo (-δ/2) (δ/2)) ∧
        closure (D.carrier : Set (X (m+1)))⊆Dhat.carrier ∧
        (Dhat.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪U ∧
        (O : Set (X (m+1))) =
          (Dhat.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1))) ∧
        (O : Set (X (m+1))) =
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ/2) 0) ∧
        (O : Set (X (m+1)))⊆U ∧ Bornology.IsBounded (O : Set (X (m+1))) ∧
        HasSmoothBoundary O ∧
        closure (O : Set (X (m+1))) =
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Icc (-δ/2) 0) ∧
        IsCompact (closure (O : Set (X (m+1)))) ∧
        frontier (Dhat.carrier : Set (X (m+1))) =
          range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2)) ∧
        frontier (O : Set (X (m+1))) =
          frontier (D.carrier : Set (X (m+1))) ∪ frontier (Dhat.carrier : Set (X (m+1))) ∧
        Disjoint (O : Set (X (m+1))) (closure (D.carrier : Set (X (m+1)))) ∧
        ∃ Bout : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))),
          (∀ i : Fin Bout.N,ContDiff ℝ ∞ (fun z => Bout.chart i z)) ∧
          (∀ i : Fin Bout.N,ContDiff ℝ ∞ (fun z => (Bout.chart i).symm z)) := by
  obtain ⟨B,he,hs,r,r₂,F,F₂,δ,hr,_hr₂,hδ,hF,_hF₂,P,hCover,
    hOpen,_hOpen₂,_hΓ,_hΓ₂,hAll,H,_H₂,hH,_hH₂⟩ :=
    exists_actual_source_paired_open_normal_collars D g g hg hg U hU hΓU
  let Ω : Set (X (m+1)) := D.carrier
  let E := sourceBoundarySharedNormalEndpoint (A := B) F g
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hZero : range (fun q : frontier Ω => E (q,0))=frontier Ω := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      change sourceBoundarySharedNormalEndpoint (A := B) F g (q,0)∈frontier Ω
      rw [sourceBoundarySharedNormalEndpoint_rest g hF q]
      exact q.property
    · intro hy
      exact ⟨⟨y,hy⟩,sourceBoundarySharedNormalEndpoint_rest g hF ⟨y,hy⟩⟩
  have hSide : ∀ q∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ),
      (E q∈Ω ↔ 0<q.2) := fun q hq => (hAll q hq).2.2.1
  have hEU : E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ)⊆U := by
    rintro y ⟨q,hq,rfl⟩
    exact (hAll q hq).1
  obtain ⟨hA,hBound,hClosure,hContain,_hK,_hKU,hExterior,hDisjoint⟩ :=
    normal_strip_enlargement_properties E δ hδ hOpen H hH Ω U
      D.carrier.isOpen D.bounded hZero hSide hEU
  obtain ⟨_hA₂,hSmooth⟩ := actual_source_normal_enlargement_hasSmoothBoundary
    D B g g hF δ hδ P hCover hOpen H hH hSide
  have hConnected := normal_strip_enlargement_isConnected E δ hδ H hH Ω D.connected hSide
  let Dhat : SmoothBoundedDomain (m+1) :=
    ⟨⟨Ω∪E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) (δ/2)),hA⟩,
      D.nonempty.mono subset_union_left,hBound,hConnected,hSmooth⟩
  have hFrontHat : frontier (Dhat.carrier : Set (X (m+1))) =
      range (fun q : frontier Ω => E (q,-δ/2)) :=
    normal_strip_enlargement_frontier E δ hδ hOpen H hH Ω
      D.carrier.isOpen D.bounded hZero hSide
  obtain ⟨hO,hSmoothO⟩ := actual_source_normal_interval_hasSmoothBoundary
    D B g g δ P hCover hOpen H hH (-δ/2) 0
      (by linarith) (by linarith) hδ
  let O : TopologicalSpace.Opens (X (m+1)) :=
    ⟨E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) 0),hO⟩
  have hCompact : IsCompact (E '' ((univ : Set (frontier Ω)) ×ˢ Icc (-δ/2) 0)) :=
    normal_closed_time_image_isCompact E δ H hH (-δ/2) 0 (by linarith) hδ
  have hOC : ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) 0) ⊆
      ((univ : Set (frontier Ω)) ×ˢ Icc (-δ/2) 0) := by
    intro q hq
    exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩
  have hBoundO : Bornology.IsBounded (O : Set (X (m+1))) :=
    hCompact.isBounded.subset (image_mono hOC)
  have hClO : closure (O : Set (X (m+1))) =
      E '' ((univ : Set (frontier Ω)) ×ˢ Icc (-δ/2) 0) :=
    normal_time_interval_closure E δ H hH (-δ/2) 0
      (by linarith) (by linarith) hδ
  have hOU : (O : Set (X (m+1)))⊆U := by
    rintro y ⟨q,hq,rfl⟩
    exact hEU ⟨q,⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,rfl⟩
  have hFrontO : frontier (O : Set (X (m+1))) =
      frontier Ω ∪ frontier (Dhat.carrier : Set (X (m+1))) := by
    change frontier (E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) 0))=_
    rw [normal_time_interval_frontier E δ hOpen H hH (-δ/2) 0
      (by linarith) (by linarith) hδ,hZero,hFrontHat,union_comm]
  obtain ⟨Bout,hout,hsout⟩ :=
    hSmoothO.hasContDiffGraphBoundary.exists_c1ExtensionAtlas (by simp) O.isOpen hBoundO
  refine ⟨B,he,hs,r,F,δ,Dhat,O,hr,hδ,hF,hOpen,hEU,?_,H,hH,rfl,
    hClosure,hContain,hExterior.symm,rfl,hOU,hBoundO,hSmoothO,hClO,?_,
    hFrontHat,hFrontO,hDisjoint,Bout,hout,hsout⟩
  · intro q hq
    rcases hAll q hq with ⟨_hU₁,_hU₂,hs₁,_hs₂,hv₁,_hv₂⟩
    exact ⟨hs₁,hv₁⟩
  · rw [hClO]
    exact hCompact

end WeightedCalderon.GreenSource
