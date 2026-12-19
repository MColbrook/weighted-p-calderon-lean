module
public import ActualSingularInteriorH1
public import PhysicalLinearEqualTraceGluing
public import CompactSmoothMetricExtension
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! A genuine bounded GLOBAL H1 gluing map for ALL actual singular DATA
full-pair states. Actual geometry constructs the gluing cutoff before all
states. The actual singular H01 completion representative and SAME DATA
boundary lift supply the interior graph, with exact whole-D weighted field
and genuine critical-gradient constraint. No G, reconstruction, trace
matching, or physical weak interface equation is supplied.
Codex AI; attributed actual completion, physical
linear equal-trace gluing, compact cutoff and graph restriction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_globalH1_coupling
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪
        frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    let M := actualSingularInteriorSpace D hp γ a hγ ha
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
    let J := actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S
    ∃ G : (partialDirichletH1 O S) × M.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
      ∀ u z,
        restrictCLM O.isOpen.measurableSet
          (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val ∧
        restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z))=J (u,z) ∧
        (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
            ((L u+z.val : Lp (Space (m+1)) 2
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
                Space (m+1) → Space (m+1)) ∧
        (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
          wkpGradientCLM (G (u,z)) x=0) := by
  dsimp only
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let J := actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S
  have hK : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  have hΓDhat : frontier (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    frontier_subset_closure.trans hClosure
  obtain ⟨χ,V,hχ,hχc,hχDhat,hV,hΓV,_hVDhat,hone,_hrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (frontier (D.carrier : Set (Space (m+1))))
      (Dhat.carrier : Set (Space (m+1))) hK Dhat.carrier.isOpen hΓDhat
  have hzero : EqOn χ (fun _ => 0) S := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hin := hχDhat hs
    change x∈frontier (Dhat.carrier : Set (Space (m+1))) at hx
    rw [Dhat.carrier.isOpen.frontier_eq] at hx
    exact hx.2 hin
  have hΓO : frontier (D.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_left
  have hDO : Disjoint (D.carrier : Set (Space (m+1))) (O : Set (Space (m+1))) := by
    apply Set.disjoint_left.mpr
    intro x hxD hxO
    rw [hExterior] at hxO
    exact hxO.2 (subset_closure hxD)
  obtain ⟨G,hG⟩ := exists_linear_globalH1_gluing_of_physical_trace
    D O hΓO S isClosed_frontier.measurableSet hFront.subset
      χ hχ hχc hzero (hone.mono hΓV) hDO J
        (actualSingularPairInteriorH1_trace D hp hp2 γ a hγ ha hne O S)
  refine ⟨G,?_⟩
  intro u z
  have hg := wkpGradientCLM_restrictCLM_ae D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z))
  rw [(hG u z).2] at hg
  refine ⟨(hG u z).1,(hG u z).2,?_,?_⟩
  · filter_upwards [hg,actualSingularPairInteriorH1_tensor D hp hp2 γ a hγ ha hne O S u z]
      with x hx ht
    exact (congrArg (tensorSqrt p (γ x) (a x)) hx.symm).trans ht
  · filter_upwards [hg,actualSingularPairInteriorH1_critical D hp hp2 γ a hγ ha hne O S u z]
      with x hx hc hax
    exact hx.symm.trans (hc hax)

end WeightedCalderon.PhysicalExterior
