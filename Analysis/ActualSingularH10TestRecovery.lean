module
public import ActualSingularH1FormCriterion
public import EnlargedH10OuterTraceRestriction
public import ActualSingularGlobalH1Coupling
public import GlobalPhysicalInterfaceTests
public import PhysicalInterfaceExactRecovery

/-! EVERY actual enlarged H01 test with the LITERAL finite-energy and
critical-gradient condition is an actual singular DATA full-pair variation.
The true outer-zero partial trace is DERIVED by shared Hausdorff trace.
The exact affine range recovers the SAME complete enlarged Sobolev graph.
The two scalar assumptions are the actual paper form-domain conditions,
not a reconstruction, weighted-membership, PDE or test-recovery certificate.
Codex AI; actual completion range and trace/gluing
proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_H10_test_recovery
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1)))∪frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) ×
      (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG : ∀ u z,
      restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1))))
        (G (u,z))=u.val ∧
      restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z))=
          actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O
            (frontier (Dhat.carrier : Set (Space (m+1)))) (u,z))
    (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hCrit : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM (zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ) x=0)
    (hEnergy : Integrable (fun x =>
      ⟪wkpGradientCLM (zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ) x,
        fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ) x)⟫_ℝ)
      (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
    let P := zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ
    ∃ (w : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
      (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule),
      w.val=restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) P ∧
      ((((actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O
        (frontier (Dhat.carrier : Set (Space (m+1)))) w)+z.val :
          Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
            Space (m+1) → Space (m+1))
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM P x)) ∧
      restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) (G (w,z))=Φ.val := by
  dsimp only
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let P := zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ
  let U := restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) P
  have hΓO : frontier (D.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_left
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  have hOP : restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) P∈partialDirichletH1 O S := by
    apply (innerSurfaceTrace_zero_iff_outer_partial Dhat O hΓhatO _).mp
    have hs := sharedSurfaceTrace_global Dhat O hΓhatO P
    rw [restrict_zeroExtend_H10 Dhat.carrier Φ] at hs
    exact hs.trans ((physicalTraceTwo_eq_zero_iff Dhat Φ.val).mpr Φ.property)
  let w : partialDirichletH1 O S := ⟨_,hOP⟩
  have hg := wkpGradientCLM_restrictCLM_ae D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) P
  have hUc : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM U x=0 := by
    filter_upwards [hg,hCrit] with x hx hc hax
    exact hx.trans (hc hax)
  have hUe : Integrable (fun x => ⟪wkpGradientCLM U x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM U x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) := by
    apply hEnergy.congr
    filter_upwards [hg] with x hx
    rw [hx]
  have had := (actual_singular_H1_admissible_iff D hp2 γ a U).mpr ⟨hUc,hUe⟩
  have htrace := physicalTrace_innerFractional_global D O hΓO P
  obtain ⟨z,hz⟩ := exists_actual_singular_pair_of_admissible_physical_trace
    D hp hp2 γ a hγ ha hne O S w U htrace had
  refine ⟨w,z,rfl,?_,?_⟩
  · have ht := actualSingularPairInteriorH1_tensor D hp hp2 γ a hγ ha hne O S w z
    rw [hz] at ht
    filter_upwards [ht,hg] with x hx hy
    exact hx.symm.trans (congrArg (tensorSqrt p (γ x) (a x)) hy)
  · have hr := physicalInterfaceExactGraphRecovery D Dhat O hExterior (G (w,z)) P
      ((hG w z).2.trans hz) (hG w z).1
    exact hr.trans (restrict_zeroExtend_H10 Dhat.carrier Φ)

end WeightedCalderon.PhysicalExterior
