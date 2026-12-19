module
public import ExteriorInteriorH1Gluing
public import PhysicalTraceKernel

/-! Concrete bounded Sobolev gluing for the two physical sides.
Every actual exterior outer-zero H1 state and actual interior H1 state
with equal genuine physical inner trace admit a global H1 representative.
Both whole derivative-graph restrictions are exact, and one bound is fixed
before ALL such states. This uses full zero-trace corrections and the actual
physical lift; no weak gluing conclusion is assumed as a premise.
Physical PDE/Green identification remains separate.
Codex AI; actual physical trace-kernel and
the checked constructed global H1 gluing operators are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
variable (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
variable (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
variable (hfaces : frontier (O : Set (ℝ^(m+1))) ⊆
  frontier (D.carrier : Set (ℝ^(m+1))) ∪ S)
variable (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
variable (hχzero : EqOn χ (fun _ => 0) S)
variable (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
variable (hDO : Disjoint (D.carrier : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))

include hΓO hS hfaces χ hχ hχc hχzero hχone hDO

theorem physicalTrace_cutoff_inner_lift (u : partialDirichletH1 O S) :
    physicalTraceTwo D
      (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (physicalHilbertLifting D (exteriorInnerTrace D O S u))) =
      physicalBoundaryValueTwo D (exteriorInnerTrace D O S u) := by
  have h := sharedSurfaceTrace_global D O hΓO
    (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone u)
  rw [exteriorGlobalH1Lift_restrict_exterior,
    exteriorGlobalH1Lift_restrict_interior D O hΓO S hS hfaces χ hχ hχc hχzero hχone hDO] at h
  exact h.symm.trans (physicalValue_innerFractionalTrace D O hΓO
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))).symm

theorem exists_bounded_globalH1_gluing_of_physical_trace :
    ∃ C : ℝ,0<C ∧
    ∀ (u : partialDirichletH1 O S)
      (U : HkSpaceOn (m+1) 1 (D.carrier : Set (ℝ^(m+1)))),
      physicalTraceTwo D U =
        physicalBoundaryValueTwo D (exteriorInnerTrace D O S u) →
      ∃ G : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))),
        restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))) G =
          (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) ∧
        restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (ℝ^(m+1)))) G = U ∧
        ‖G‖≤C*(‖u‖+‖U‖) := by
  let H := exteriorInteriorGlobalH1Gluing D O hΓO S hS hfaces χ hχ hχc hχzero hχone
  let B0 : partialDirichletH1 O S →L[ℝ]
      HkSpaceOn (m+1) 1 (D.carrier : Set (ℝ^(m+1))) :=
    (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc).comp
      ((physicalHilbertLifting D).comp (exteriorInnerTrace D O S))
  let C := (‖H‖+1)*(‖B0‖+1)
  have hC : 0<C := mul_pos (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro u U htrace
  have hB0 : physicalTraceTwo D (B0 u) =
      physicalBoundaryValueTwo D (exteriorInnerTrace D O S u) :=
    physicalTrace_cutoff_inner_lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone hDO u
  have hzero := (physicalTraceTwo_eq_iff_sub_mem_H10 D U (B0 u)).mp
    (htrace.trans hB0.symm)
  let W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (ℝ^(m+1))) :=
    ⟨U-B0 u,hzero⟩
  let G := H (u,W)
  have hW : ‖W‖≤‖U‖+‖B0‖*‖u‖ := by
    change ‖U-B0 u‖≤_
    have h1 := norm_sub_le U (B0 u)
    have h2 := B0.le_opNorm u
    linarith
  have hprod : ‖(u,W)‖≤(‖B0‖+1)*(‖u‖+‖U‖) := by
    rw [Prod.norm_def]
    apply max_le
    · nlinarith [norm_nonneg u,norm_nonneg U,norm_nonneg B0]
    · exact hW.trans (by nlinarith [norm_nonneg u,norm_nonneg U,norm_nonneg B0])
  refine ⟨G,exteriorInteriorGlobalH1Gluing_exterior D O hΓO S hS hfaces χ hχ hχc
    hχzero hχone hDO u W,?_,?_⟩
  · have h := exteriorInteriorGlobalH1Gluing_interior D O hΓO S hS hfaces χ hχ hχc
      hχzero hχone hDO u W
    change restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1)))) G = _
    exact h.trans (by change B0 u+(U-B0 u)=U; abel)
  · calc
      ‖G‖≤‖H‖*‖(u,W)‖ := H.le_opNorm (u,W)
      _≤‖H‖*((‖B0‖+1)*(‖u‖+‖U‖)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg H)
      _≤C*(‖u‖+‖U‖) := by
        dsimp only [C]
        nlinarith [norm_nonneg H,norm_nonneg B0,norm_nonneg u,norm_nonneg U]

end WeightedCalderon.PhysicalExterior
