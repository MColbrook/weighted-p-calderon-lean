module

public import LocalDJH10Equation
public import SingularSmoothPositivity

/-! Exact action of the genuine constrained singular source inverse on
compact regular-region tests. The original background may vanish anywhere
outside the compact regular test region. Ambient flux/source integrability,
critical admissibility and the all-H10 identity are proved in the imported
compact-flux chain, so actual variational uniqueness identifies S f_phi.
No global upper tensor bound or inverse-action certificate is supplied.
Author: Codex AI. The actual constrained singular
source operator is attributed to Codex AI; its pinned
Mathlib/PDEAtlas Hilbert/trace/density attribution is retained. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 theorem smoothPositiveWeight_contDiffOn_regular
    (D : SmoothBoundedDomain (m+1)) (γ : Space (m+1) → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ) (R : Set (Space (m+1))) (hRΩ : R ⊆ D.carrier) :
    ContDiffOn ℝ ∞ γ R := by
  obtain ⟨U,hU,hSmooth⟩ := hγ.1
  exact hSmooth.mono (fun x hx ↦ hU (subset_closure (hRΩ hx)))

 variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R) (hRΩ : R ⊆ D.carrier)
    (haR : ContDiffOn ℝ ∞ a R) (hne : ∀ x ∈ R, a x ≠ 0)

/-- The actual smooth compact negative divergence as a true ambient source. -/
 def singularDJTestForcing (φ : TestFunctionOn (m+1) R) :
    Lp ℝ 2 (domainMeasure D.carrier) :=
  localDJForcingLp R (D.carrier : Set (Space (m+1))) hR p γ a
    (smoothPositiveWeight_contDiffOn_regular D γ hγ R hRΩ) haR hne φ

 theorem actualSingularSource_test_inverse (φ : TestFunctionOn (m+1) R) :
    SingularSource.actualSingularSource D hp hp2 γ a hγ ha
      (singularDJTestForcing (p := p) D γ a hγ R hR hRΩ haR hne φ) =
        testFunctionToH10 (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ) := by
  let F := singularDJTestForcing (p := p) D γ a hγ R hR hRΩ haR hne φ
  let U := testFunctionToH10 (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ)
  have hU : SingularSource.IsH10SourceSolution D p γ a F U :=
    regularTestAmbient_sourceSolution D R hR hRΩ p γ a
      (smoothPositiveWeight_contDiffOn_regular D γ hγ R hRΩ) haR hne φ
  exact (((SingularSource.exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ ha).choose_spec.1 F).2.1 U hU).symm

 theorem actualSingularSource_test_base_ae (φ : TestFunctionOn (m+1) R) :
    (wkpBaseCoordinateCLM (SingularSource.actualSingularSource D hp hp2 γ a hγ ha
      (singularDJTestForcing (p := p) D γ a hγ R hR hRΩ haR hne φ)).val : Space (m+1) → ℝ)
        =ᵐ[domainMeasure D.carrier] φ.1.toFun := by
  rw [actualSingularSource_test_inverse D hp hp2 γ a hγ ha R hR hRΩ haR hne φ]
  exact baseCoordCLM_testFunction_apply_ae (regularTestAmbient R (D.carrier : Set (Space (m+1))) hRΩ φ)

end WeightedCalderon.GreenSource
