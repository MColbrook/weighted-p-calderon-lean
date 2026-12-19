module
public import SourceNormalEnlargementBoundary
public import ConnectedNormalStripEnlargement
import Mathlib.Tactic

/-! A genuine SMOOTH BOUNDED CONNECTED physical enlargement from only the
original source domain, a smooth SPD metric and prescribed boundary room.
The actual atlas, shared normal flow, collar inverse and local chart covering
are constructed by the accepted source factory. The new domain is the literal
half-width normal union, contains the original closure, has exactly the true
negative-time added exterior and exactly the negative half-width outer face.
No enlarged domain, smooth boundary, connectedness, collar or inverse
certificate is a premise. This geometric result supplies no exterior H1
realization, Green initialization or inverse uniqueness.
New Codex AI; attributed source geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_smooth_normal_enlargement
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ)
      (Dhat : SmoothBoundedDomain (m+1)),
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
        (Dhat.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1))) =
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ/2) 0) ∧
        frontier (Dhat.carrier : Set (X (m+1))) =
          range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2)) ∧
        IsCompact (E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
          Icc (-δ/2) (δ/2))) ∧
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
          Icc (-δ/2) (δ/2))⊆U := by
  obtain ⟨B,he,hs,r,r₂,F,F₂,δ,hr,_hr₂,hδ,hF,hF₂,P,hCover,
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
  obtain ⟨hA,hBound,hClosure,hContain,hK,hKU,hExterior,_hDisjoint⟩ :=
    normal_strip_enlargement_properties E δ hδ hOpen H hH Ω U
      D.carrier.isOpen D.bounded hZero hSide hEU
  obtain ⟨_hA₂,hSmooth⟩ := actual_source_normal_enlargement_hasSmoothBoundary
    D B g g hF δ hδ P hCover hOpen H hH hSide
  have hConnected := normal_strip_enlargement_isConnected E δ hδ H hH Ω D.connected hSide
  let Dhat : SmoothBoundedDomain (m+1) :=
    ⟨⟨Ω∪E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) (δ/2)),hA⟩,
      D.nonempty.mono subset_union_left,hBound,hConnected,hSmooth⟩
  refine ⟨B,he,hs,r,F,δ,Dhat,hr,hδ,hF,hOpen,hEU,?_,H,hH,rfl,
    hClosure,hContain,hExterior,?_,hK,hKU⟩
  · intro q hq
    rcases hAll q hq with ⟨_hU₁,_hU₂,hs₁,_hs₂,hv₁,_hv₂⟩
    exact ⟨hs₁,hv₁⟩
  · exact normal_strip_enlargement_frontier E δ hδ hOpen H hH Ω
      D.carrier.isOpen D.bounded hZero hSide

end WeightedCalderon.GreenSource
