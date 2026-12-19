module
public import ActualSourceExteriorPoincare
public import PartialDirichletPoincare
public import ExteriorSupportedPoincare
import Mathlib.Tactic

/-! SOURCE-ONLY actual exterior Hilbert/Poincare realization.
The full geometric H1(O) class with zero trace ONLY on the genuine outer
frontier of Dhat has a proved Poincare estimate. The inner trace is free.
All physical geometry, both actual trace atlases and C>0 are constructed
before all states. Genuine partial zero extension is proved internally;
no exterior Hilbert/Poincare/extension/face certificate is supplied.
Physical inner trace/lifting, weighted forms and Green initialization remain
separate. Codex AI; prior actual geometry and the
attributed PDEAtlas/Mathlib trace, zero-extension and coercivity reused. -/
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

theorem exists_actual_source_partial_dirichlet_exterior_poincare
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
        frontier (Dhat.carrier : Set (X (m+1))) =
          range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2)) ∧
        frontier (O : Set (X (m+1))) =
          frontier (D.carrier : Set (X (m+1))) ∪ frontier (Dhat.carrier : Set (X (m+1))) ∧
        letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
        ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
          ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))‖ := by
  obtain ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,Cs,hCs,hSupported⟩ :=
    exists_actual_source_supported_exterior_poincare D g hg U hU hΓU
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
  have hSideOnly : ∀ q∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ),
      (E q∈Ω ↔ 0<q.2) := fun q hq => (hSide q hq).1
  have hFrontHat : frontier (Dhat.carrier : Set (X (m+1))) =
      range (fun q : frontier Ω => E (q,-δ/2)) := by
    rw [hHat]
    exact normal_strip_enlargement_frontier E δ hδ hOpen H hH Ω
      D.carrier.isOpen D.bounded hZero hSideOnly
  have hFrontO : frontier (O : Set (X (m+1))) =
      frontier Ω ∪ frontier (Dhat.carrier : Set (X (m+1))) := by
    rw [hO,normal_time_interval_frontier E δ hOpen H hH (-δ/2) 0
      (by linarith) (by linarith) hδ,hZero,hFrontHat,union_comm]
  have hFace : frontier (O : Set (X (m+1))) ∩ (A : Set (X (m+1))) ⊆
      frontier (Dhat.carrier : Set (X (m+1))) := by
    rintro x ⟨hxF,hxA⟩
    rw [hFrontO] at hxF
    rcases hxF with hxΓ | hxOuter
    · exact False.elim
        (Set.disjoint_left.mp hDisjointA hxA (frontier_subset_closure hxΓ))
    · exact hxOuter
  letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
  obtain ⟨Cp,hCp,hPoincare⟩ := partialDirichlet_poincare_of_supported A O hBoundA
    (frontier (Dhat.carrier : Set (X (m+1)))) isClosed_frontier.measurableSet hFace hOA
    ⟨Cs,hCs,hSupported⟩
  refine ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,hFrontHat,hFrontO,Cp,hCp,hPoincare⟩

end WeightedCalderon.GreenSource
