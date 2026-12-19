module
public import PhysicalH1InterfaceGluing

/-! A bounded linear global H1 gluing map for any actual bounded interior
graph map with the genuine physical inner trace. The correction is proved
to lie in actual H01 by the real trace kernel before codRestriction. Both
whole Sobolev graphs are preserved. This linear assembly is used below
with the actual singular closure representative and physical boundary lift.
Codex AI; actual trace-kernel, full H01 zero extension
and checked physical gluing proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_linear_globalH1_gluing_of_physical_trace
    (D : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (D.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (S : Set (Space (m+1))) (hS : MeasurableSet S)
    (hfaces : frontier (O : Set (Space (m+1)))⊆
      frontier (D.carrier : Set (Space (m+1)))∪S)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχzero : EqOn χ (fun _ => 0) S)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (Space (m+1)))))
    (hDO : Disjoint (D.carrier : Set (Space (m+1))) (O : Set (Space (m+1))))
    (J : (partialDirichletH1 O S) × Y →L[ℝ]
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (hJ : ∀ u z,physicalTraceTwo D (J (u,z))=
      physicalBoundaryValueTwo D (exteriorInnerTrace D O S u)) :
    ∃ G : (partialDirichletH1 O S) × Y →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
      ∀ u z,
        restrictCLM O.isOpen.measurableSet
          (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val ∧
        restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z))=J (u,z) := by
  let B0 : partialDirichletH1 O S →L[ℝ]
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))) :=
    (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc).comp
      ((physicalHilbertLifting D).comp (exteriorInnerTrace D O S))
  have hB0 (u : partialDirichletH1 O S) :
      physicalTraceTwo D (B0 u)=physicalBoundaryValueTwo D (exteriorInnerTrace D O S u) :=
    physicalTrace_cutoff_inner_lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone hDO u
  let T : (partialDirichletH1 O S) × Y →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))) :=
    (J-B0.comp (ContinuousLinearMap.fst ℝ _ _)).codRestrict
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule
      (by
        rintro ⟨u,z⟩
        exact (physicalTraceTwo_eq_iff_sub_mem_H10 D (J (u,z)) (B0 u)).mp
          ((hJ u z).trans (hB0 u).symm))
  let H := exteriorInteriorGlobalH1Gluing D O hΓO S hS hfaces χ hχ hχc hχzero hχone
  let P := (ContinuousLinearMap.fst ℝ (partialDirichletH1 O S) Y).prod T
  let G := H.comp P
  refine ⟨G,?_⟩
  intro u z
  refine ⟨exteriorInteriorGlobalH1Gluing_exterior D O hΓO S hS hfaces
    χ hχ hχc hχzero hχone hDO u (T (u,z)),?_⟩
  have hi := exteriorInteriorGlobalH1Gluing_interior D O hΓO S hS hfaces
    χ hχ hχc hχzero hχone hDO u (T (u,z))
  exact hi.trans (by change B0 u+(J (u,z)-B0 u)=J (u,z); abel)

end WeightedCalderon.PhysicalExterior
