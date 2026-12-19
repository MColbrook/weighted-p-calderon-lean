module
public import ActualSingularRegularGlobalTest
public import ActualSingularH1FormCriterion

/-! A genuine compact global test supported in a positive source band
belongs to the literal constrained finite-energy H01(Dhat) test class.
The weak gradient is that of the actual native H01 test; no admissibility
certificate is assumed. Codex AI, reusing the
attributed regular-lift proof and pinned smooth Sobolev graph identities. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem actual_singular_regular_H10_test
    (D Dhat : SmoothBoundedDomain (m+1))
    (hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (δ : ℝ) (hδ : 0<δ) (V : Set (Space (m+1)))
    (hband : ∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖)
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆V)
    (hφDhat : tsupport φ.1.toFun⊆(Dhat.carrier : Set (Space (m+1)))) :
    let Φ := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal))
      (⟨φ.1,hφDhat⟩ : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))))
    (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM Φ.val x=0) ∧
    Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) := by
  dsimp only
  let Φ := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal))
    (⟨φ.1,hφDhat⟩ : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))))
  let U := restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1))))
      (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
  have hU := (actual_singular_H1_admissible_iff D hp2 γ a U).mp
    (actual_singular_global_test_admissible D hp hp2 γ a hγ ha δ hδ V hband φ hφ)
  have hΦg : (wkpGradientCLM Φ.val : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
        gradient φ.1.toFun :=
    AnchoredBall.smoothGraph_gradient_ae (Dhat.carrier : Set (Space (m+1)))
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
  have hg : (wkpGradientCLM Φ.val : Space (m+1) → Space (m+1))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        wkpGradientCLM U :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hDDhat hΦg)
      (physicalTestRestriction_gradient_ae D.carrier φ).symm
  refine ⟨?_,hU.2.congr ?_⟩
  · filter_upwards [hg,hU.1] with x hx hy hax
    exact hx.trans (hy hax)
  · filter_upwards [hg] with x hx
    rw [hx]

end WeightedCalderon.PhysicalExterior
