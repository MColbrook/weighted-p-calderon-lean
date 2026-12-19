module
public import ActualSourceNormalExterior
public import ExteriorSupportedPoincare
import Mathlib.Tactic

/-! SOURCE-ONLY coupled physical enlarged domain, larger bounded exterior
support room and genuine supported H1 Poincare estimate. BOTH smooth trace
atlases and the constant are CONSTRUCTED before all states, from D, a globally
smooth SPD metric and the prescribed boundary room. No exterior Hilbert,
Poincare, kernel, trace-atlas or normal-collar certificate is a final premise.
The inner physical frontier remains free; equivalence with the entire outer-
zero-trace H1 class and the physical weighted forms/Green step remain separate.
Codex AI; actual normal geometry, PDEAtlas C1/Rellich/
compact-coercivity and checked supported Sobolev proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.PhysicalExterior
open SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_supported_exterior_poincare
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ)
      (Dhat : SmoothBoundedDomain (m+1))
      (A O : TopologicalSpace.Opens (X (m+1))),
      0<r ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r F ∧
      let E := sourceBoundarySharedNormalEndpoint (A := B) F g
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ
      IsOpen (E '' V) ∧ E '' V⊆U ∧
      (∀ q∈V,(E q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
        ‖q.2 • sourceBoundaryMetricNormal (A := B) g q.1‖<r) ∧
      (Dhat.carrier : Set (X (m+1))) =
        (D.carrier : Set (X (m+1))) ∪
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
            Ioo (-δ/2) (δ/2)) ∧
      (A : Set (X (m+1))) =
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-7*δ/8) 0) ∧
      (O : Set (X (m+1))) =
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ/2) 0) ∧
      closure (D.carrier : Set (X (m+1)))⊆Dhat.carrier ∧
      (O : Set (X (m+1))) =
        (Dhat.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1))) ∧
      (O : Set (X (m+1)))⊆A ∧ (A : Set (X (m+1)))⊆U ∧
      Bornology.IsBounded (A : Set (X (m+1))) ∧
      Bornology.IsBounded (O : Set (X (m+1))) ∧
      HasSmoothBoundary A ∧ HasSmoothBoundary O ∧
      Disjoint (A : Set (X (m+1))) (closure (D.carrier : Set (X (m+1)))) ∧
      ∃ BA : Boundary.C1ExtensionAtlas (m+1) (A : Set (X (m+1))),
        (∀ i : Fin BA.N,ContDiff ℝ ∞ (fun z => BA.chart i z)) ∧
        (∀ i : Fin BA.N,ContDiff ℝ ∞ (fun z => (BA.chart i).symm z)) ∧
      ∃ BO : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))),
        (∀ i : Fin BO.N,ContDiff ℝ ∞ (fun z => BO.chart i z)) ∧
        (∀ i : Fin BO.N,ContDiff ℝ ∞ (fun z => (BO.chart i).symm z)) ∧
      ∃ H : V ≃ₜ (E '' V),
        (∀ q,(H q : X (m+1))=E (q : frontier (D.carrier : Set (X (m+1))) × ℝ)) ∧
        ∃ C : ℝ,0<C ∧ ∀ u : supportedH1 (A : Set (X (m+1))) (O : Set (X (m+1))),
          ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (A : Set (X (m+1))))‖ := by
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
  obtain ⟨hHat,hBoundHat,hClosure,_hHatU,_hK,_hKU,hExterior,_hDisjoint⟩ :=
    normal_strip_enlargement_properties E δ hδ hOpen H hH Ω U
      D.carrier.isOpen D.bounded hZero hSide hEU
  obtain ⟨_hHat₂,hSmoothHat⟩ := actual_source_normal_enlargement_hasSmoothBoundary
    D B g g hF δ hδ P hCover hOpen H hH hSide
  let Dhat : SmoothBoundedDomain (m+1) :=
    ⟨⟨Ω∪E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) (δ/2)),hHat⟩,
      D.nonempty.mono subset_union_left,hBoundHat,
      normal_strip_enlargement_isConnected E δ hδ H hH Ω D.connected hSide,hSmoothHat⟩
  obtain ⟨hA,hSmoothA⟩ := actual_source_normal_interval_hasSmoothBoundary
    D B g g δ P hCover hOpen H hH (-7*δ/8) 0
      (by linarith) (by linarith) hδ
  obtain ⟨hO,hSmoothO⟩ := actual_source_normal_interval_hasSmoothBoundary
    D B g g δ P hCover hOpen H hH (-δ/2) 0
      (by linarith) (by linarith) hδ
  let A : TopologicalSpace.Opens (X (m+1)) :=
    ⟨E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-7*δ/8) 0),hA⟩
  let O : TopologicalSpace.Opens (X (m+1)) :=
    ⟨E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) 0),hO⟩
  have hCompact := normal_closed_time_image_isCompact E δ H hH (-7*δ/8) 0
    (by linarith) hδ
  have hBoundA : Bornology.IsBounded (A : Set (X (m+1))) :=
    hCompact.isBounded.subset (image_mono (by
      intro q hq
      exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩))
  have hOA : (O : Set (X (m+1)))⊆A := image_mono (by
    intro q hq
    exact ⟨mem_univ _,by linarith [hq.2.1],hq.2.2⟩)
  have hBoundO : Bornology.IsBounded (O : Set (X (m+1))) := hBoundA.subset hOA
  have hAU : (A : Set (X (m+1)))⊆U := by
    rintro y ⟨q,hq,rfl⟩
    exact hEU ⟨q,⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,rfl⟩
  have hDisjointA : Disjoint (A : Set (X (m+1))) (closure Ω) :=
    normal_negative_time_image_disjoint_closure E δ hδ hOpen H hH Ω hSide
      (-7*δ/8) (by linarith)
  obtain ⟨BA,hea,hsa⟩ :=
    hSmoothA.hasContDiffGraphBoundary.exists_c1ExtensionAtlas (by simp) A.isOpen hBoundA
  obtain ⟨BO,heo,hso⟩ :=
    hSmoothO.hasContDiffGraphBoundary.exists_c1ExtensionAtlas (by simp) O.isOpen hBoundO
  letI : Boundary.C1ExtensionAtlas (m+1)
      (E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-7*δ/8) 0)) := BA
  obtain ⟨C,hC,hEstimate⟩ := supported_normal_exterior_poincare E δ hδ hOpen H hH
  refine ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,?_,rfl,rfl,rfl,hClosure,
    hExterior.symm,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,C,hC,hEstimate⟩
  intro q hq
  rcases hAll q hq with ⟨_hU₁,_hU₂,hs₁,_hs₂,hv₁,_hv₂⟩
  exact ⟨hs₁,hv₁⟩

end WeightedCalderon.GreenSource
