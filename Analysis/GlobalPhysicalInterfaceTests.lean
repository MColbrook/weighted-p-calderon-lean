module
public import ActualSuperquadraticH1Variation
public import SharedPhysicalBoundaryTrace

/-! Genuine physical global tests give admissible full-pair variations.
The exterior restriction has its actual outer trace zero by the support
condition; its inner trace matches the actual interior restriction by
global H1 density. The weighted correction is in the exact DATA closure
by genuine H01 approximation. Codex AI, reusing
the pinned classical trace and existing density/trace-kernel proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem physicalTrace_innerFractional_global
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (Φ : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) :
    physicalTraceTwo D (restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1)))) Φ) =
    physicalBoundaryValueTwo D (innerFractionalTrace D O
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))) Φ)) := by
  rw [physicalValue_innerFractionalTrace D O hΓO,sharedSurfaceTrace_global D O hΓO]

theorem globalTest_mem_partialDirichlet_of_support
    (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (φ : TestFunctionOn (m+1) (univ : Set (ℝ^(m+1))))
    (hφ : tsupport φ.1.toFun ⊆ (Dhat.carrier : Set (ℝ^(m+1)))) :
    globalTestFunctionToDomainW1pLinear
      (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ ∈
        partialDirichletH1 O (frontier (Dhat.carrier : Set (ℝ^(m+1)))) := by
  apply (mem_partialDirichletH1_iff O _ _).mpr
  rw [trace_classical]
  have hv := ae_restrict_of_ae (s := frontier (Dhat.carrier : Set (ℝ^(m+1))))
    (globalTestFunctionBoundaryLpLinear_apply_ae
      (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ)
  have hf : ∀ᵐ x ∂(surfaceMeasure (O : Set (ℝ^(m+1)))).restrict
      (frontier (Dhat.carrier : Set (ℝ^(m+1)))),
      x ∈ frontier (Dhat.carrier : Set (ℝ^(m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hv,hf] with x hx hxf
  rw [hx]
  by_contra hne
  have hi := hφ (subset_tsupport φ.1.toFun hne)
  have hnot : x ∉ (Dhat.carrier : Set (ℝ^(m+1))) := by
    rw [Dhat.carrier.isOpen.frontier_eq] at hxf
    exact hxf.2
  exact hnot hi

theorem exists_actual_superquadratic_global_test_variation
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (D Dhat : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (φ : TestFunctionOn (m+1) (univ : Set (ℝ^(m+1))))
    (hφ : tsupport φ.1.toFun ⊆ (Dhat.carrier : Set (ℝ^(m+1)))) :
    ∃ (w : partialDirichletH1 O (frontier (Dhat.carrier : Set (ℝ^(m+1)))))
      (z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule),
      w.val = globalTestFunctionToDomainW1pLinear
        (m := m) (Ω := (O : Set (ℝ^(m+1)))) (2 : ENNReal) φ ∧
      actualSuperquadraticBoundaryLift D hp γ a hγ ha
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (ℝ^(m+1)))) w) + z.val =
        actualSuperquadraticGradient D hp γ a hγ ha
          ((restrictCLM D.carrier.isOpen.measurableSet
            (subset_univ (D.carrier : Set (ℝ^(m+1)))))
              (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) := by
  let w : partialDirichletH1 O (frontier (Dhat.carrier : Set (ℝ^(m+1)))) :=
    ⟨_,globalTest_mem_partialDirichlet_of_support Dhat O φ hφ⟩
  have htrace := physicalTrace_innerFractional_global D O hΓO
    (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
  obtain ⟨z,hz⟩ := exists_actual_superquadratic_H1_variation_of_trace
    D hp γ a hγ ha
    (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (ℝ^(m+1)))) w)
    ((restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1)))))
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) htrace
  exact ⟨w,z,rfl,hz⟩

end WeightedCalderon.PhysicalExterior
