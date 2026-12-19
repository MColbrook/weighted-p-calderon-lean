module
public import ActualSuperquadraticH1Variation
public import SuperquadraticTestDensity
public import SmoothTestRestriction
public import PhysicalSmoothTestGradient
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero

/-! The actual superquadratic completion readout recovers EVERY true H01
field, not merely the original compact smooth tests. The bounded H01
weighted embedding uses the exact DATA tensor and closure. Genuine H01
test density then identifies the entire local graph with the restriction
of the actual zero extension. This supplies real test recovery for a
coupled Green-source construction. No new density or recovery certificate
is assumed beyond the existing constructed readout's exact test values.
Codex AI; pinned H01 density/zero-extension and
the attributed actual weighted completion/test proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def actualSuperquadraticH10Embedding
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))) →L[ℝ]
      (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule :=
  ((actualSuperquadraticGradient D hp γ a hγ ha).comp
    (wkp0SubmoduleOn (n := m+1) (k := 1) (p := (2 : ENNReal))
      (Ω := (D.carrier : Set (Space (m+1))))).subtypeL).codRestrict
        (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule
          (fun U => actualSuperquadraticGradient_mem_of_H10 D hp γ a hγ ha U)

theorem actualSuperquadraticH10Embedding_on_test
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (φ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1)))) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let ψ : SmoothTest D.carrier :=
      ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
    actualSuperquadraticH10Embedding D hp γ a hγ ha
      (testFunctionToWkp0 (k := 1) (p := (2 : ENNReal)) φ) =
    testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp ψ := by
  dsimp only
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let ψ : SmoothTest D.carrier :=
    ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
  apply Subtype.ext
  apply Lp.ext
  have hg := AnchoredBall.smoothGraph_gradient_ae
    (D.carrier : Set (Space (m+1))) φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
  filter_upwards [actualSuperquadraticGradient_apply_ae D hp γ a hγ ha
    (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ),hg,
    coeFn_testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
      b.weight_nonneg b.weight_upper b.field_memLp ψ] with x hAx hgx hEx
  exact hAx.trans ((congrArg (tensorSqrt p (γ x) (a x)) hgx).trans hEx.symm)

theorem actualSuperquadraticReadout_on_H10
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 V)
    (hi : let b := actualContinuousSourceBounds D p γ a hγ ha
      ∀ ψ : SmoothTest D.carrier,
        I (testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
          b.weight_nonneg b.weight_upper b.field_memLp ψ)=testRestriction D V hV ψ)
    (U : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    I (actualSuperquadraticH10Embedding D hp γ a hγ ha U) =
      restrictCLM hV.measurableSet (subset_univ V)
        (zeroExtendWkp0 D.carrier.isOpen.measurableSet U) := by
  let A := I.comp (actualSuperquadraticH10Embedding D hp γ a hγ ha)
  let B := (restrictCLM (n := m+1) (k := 1) (p := (2 : ENNReal))
    hV.measurableSet (subset_univ V)).comp
      (zeroExtendWkp0 (k := 1) (p := (2 : ENNReal)) D.carrier.isOpen.measurableSet)
  have hClosed : IsClosed {U | A U=B U} := isClosed_eq A.continuous B.continuous
  have hTest : Set.range (testFunctionToWkp0Linear (n := m+1) (k := 1)
      (p := (2 : ENNReal)) (Ω := (D.carrier : Set (Space (m+1))))) ⊆
        {U | A U=B U} := by
    rintro _ ⟨φ,rfl⟩
    change I (actualSuperquadraticH10Embedding D hp γ a hγ ha
      (testFunctionToWkp0 (k := 1) (p := (2 : ENNReal)) φ)) =
        restrictCLM hV.measurableSet (subset_univ V)
          (zeroExtendWkp0 D.carrier.isOpen.measurableSet
            (testFunctionToWkp0 (k := 1) (p := (2 : ENNReal)) φ))
    rw [actualSuperquadraticH10Embedding_on_test,hi,zeroExtendWkp0_testFunction]
    apply wkpBaseCoordinateCLM_injective hV
    apply Lp.ext
    let ψ : SmoothTest D.carrier :=
      ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
    exact (testRestrictionFun_base D V ψ).trans
      (physicalTestRestriction_base_ae (⟨V,hV⟩ : TopologicalSpace.Opens (Space (m+1)))
        (⟨φ.1,subset_univ _⟩ : TestFunctionOn (m+1) univ)).symm
  exact (closure_minimal hTest hClosed)
    (denseRange_testFunctionToWkp0Linear (n := m+1) (k := 1)
      (p := (2 : ENNReal)) (Ω := (D.carrier : Set (Space (m+1)))) U)

end WeightedCalderon.PhysicalExterior
