module

public import LocalH10TensorPairing
public import SingularSmoothPositivity
public import CutoffTestDensity

/-! Literal cutoff-tested equations for the actual constrained singular
source inverse, in every genuine noncritical collar. Smooth compact
tests have the actual DJ source equation. A true bounded coefficient
form and the proved H10 cutoff-test density extend that equation to
cutoffs of every H10 test. No global upper tensor bound, artificial
shift, or desired boundary regularity certificate is used.
Author: Codex AI; prior PDEAtlas/Mathlib and
actual singular inverse attribution is retained. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SingularSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace Gradient Distributions

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actualSingularSource_local_cutoff_tests
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (W : Set (Space (m+1))) (hW : IsOpen W)
    (hne : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ W, a x ≠ 0)
    (A : Fin (m+1) → Fin (m+1) →
      DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hA : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), x ∈ W →
        A i j x = LinearizedLocal.coefficient p γ a i j x)
    (F : Lp ℝ 2 (domainMeasure D.carrier))
    (ρ : 𝓓((⊤ : Opens (Space (m+1))), ℝ)) (hρ : tsupport ρ.toFun ⊆ W)
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (actualSingularSource D hp hp2 γ a hγ ha F)
      (cutoffH10 D.carrier.isOpen ρ v) =
        loadFunctional F (cutoffH10 D.carrier.isOpen ρ v) := by
  apply cutoff_test_equation_dense D.carrier.isOpen W ρ hρ
    (variableCoeffForm (multiplicationCoefficientOperator A)
      (actualSingularSource D hp hp2 γ a hγ ha F))
    (loadFunctional F) ?_ v
  intro φ hφ
  let σ : SmoothTest D.carrier :=
    ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
  have hσ : atlasTestOfSmooth σ = φ := by
    apply Subtype.ext
    ext x
    rfl
  have hsupport : tsupport (σ : Space (m+1) → ℝ) ⊆ W := hφ
  have hpair := LinearizedLocal.local_H10_form_eq_tensor_test
    D p γ a W A hA (actualSingularSource D hp hp2 γ a hγ ha F) σ hsupport
  rw [hσ] at hpair
  rw [hpair,loadFunctional_apply,inner_base_testFunction_eq_integral]
  exact (actualSingularSource_smoothTest D hp hp2 γ a hγ ha F σ
    (fun x hx => hne x ⟨σ.tsupport_subset hx,hsupport hx⟩)).2.2

end WeightedCalderon.SingularSource
end
