module
public import ActualSourcePartialDirichletExterior
public import ExteriorInnerLifting
public import SourceExtension
public import PartialDirichletPoincare
public import ExteriorSupportedPoincare
import Mathlib.Tactic

/-! SOURCE-ONLY realization of the physical exterior trace and lifting.
The genuine full outer-zero-trace H1 space has its bounded inner trace into
the independently defined physical H^(1/2)(frontier D) graph. Its physical
surface value is the exterior's actual geometric trace. A bounded right
inverse is constructed using ONE compact smooth cutoff, equal to one on
the entire inner frontier and supported in U intersect Dhat. All physical
geometry, atlases, cutoff, maps and Poincare constant precede all states.
Weighted physical energy/forms and Green initialization remain separate.
Codex AI; actual reviewed geometry, partial zero
extension and attributed PDEAtlas/Mathlib trace and lifting reused. -/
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

theorem exists_actual_source_exterior_trace_lifting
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
        ∃ (χ : X (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
          tsupport χ ⊆ U ∩ (Dhat.carrier : Set (X (m+1))) ∧
          EqOn χ (fun _ => 1) (frontier (D.carrier : Set (X (m+1)))) ∧
        ∃ hχzero : EqOn χ (fun _ => 0) (frontier (Dhat.carrier : Set (X (m+1)))),
        ∃ hΓO : frontier (D.carrier : Set (X (m+1))) ⊆ frontier (O : Set (X (m+1))),
          (∀ u : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
            physicalBoundaryValueTwo D
              (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (X (m+1)))) u) =
            innerSurfaceTrace D O hΓO (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))) ∧
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (X (m+1))))).comp
            (exteriorInnerLift D O (frontier (Dhat.carrier : Set (X (m+1))))
              isClosed_frontier.measurableSet χ hχ hχc hχzero) =
            ContinuousLinearMap.id ℝ (BoundaryData D 2) ∧
        ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
          ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))‖ := by
  obtain ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,hFrontHat,hFrontO,C,hC,hPoincare⟩ :=
    exists_actual_source_partial_dirichlet_exterior_poincare D g hg U hU hΓU
  have hΓ : IsCompact (frontier (D.carrier : Set (X (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hΓRoom : frontier (D.carrier : Set (X (m+1))) ⊆
      U ∩ (Dhat.carrier : Set (X (m+1))) :=
    fun x hx => ⟨hΓU hx,hClosure (frontier_subset_closure hx)⟩
  obtain ⟨χ,V,hχ,hχc,hχRoom,_hV,hΓV,_hVRoom,hχoneV,_hχRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (frontier (D.carrier : Set (X (m+1))))
      (U ∩ (Dhat.carrier : Set (X (m+1)))) hΓ (hU.inter Dhat.carrier.isOpen) hΓRoom
  have hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (X (m+1)))) :=
    fun _ hx => hχoneV (hΓV hx)
  have hχzero : EqOn χ (fun _ => 0) (frontier (Dhat.carrier : Set (X (m+1)))) := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxχ
    rw [Dhat.carrier.isOpen.frontier_eq] at hx
    exact hx.2 (hχRoom hxχ).2
  have hΓO : frontier (D.carrier : Set (X (m+1))) ⊆ frontier (O : Set (X (m+1))) := by
    rw [hFrontO]
    exact subset_union_left
  letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
  refine ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,hFrontHat,hFrontO,χ,hχ,hχc,hχRoom,hχone,hχzero,hΓO,
    ?_,exteriorInnerTrace_comp_innerLift D O hΓO
      (frontier (Dhat.carrier : Set (X (m+1)))) isClosed_frontier.measurableSet
      χ hχ hχc hχzero hχone,C,hC,hPoincare⟩
  intro u
  exact physicalValue_innerFractionalTrace D O hΓO
    (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))

end WeightedCalderon.GreenSource
