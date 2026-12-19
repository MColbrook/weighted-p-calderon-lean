module

public import UniformFamilyAdjoint

/-! Literal compact-test operator and adjoint of the actual coefficient family.
These are concrete differential operators, not fields specifying a desired PDE bridge.
Author: Codex AI; adjoint calculus reused from the analytic-review agent. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

def familyTestOperator (W : UniformEllipticFamily n) (s : SmallParameter W.radius) :
    Module.End ℝ (SmoothTest Ω) :=
  secondOrderTestOperator (s : ℝ) (W.coefficient s (.inl ())) (W.smooth s _)
    (fun i ↦ W.coefficient s (.inr (.inl i))) (fun i ↦ W.smooth s _)
    (fun i j ↦ W.coefficient s (.inr (.inr (i,j)))) (fun i j ↦ W.smooth s _)

def familyTestAdjoint (W : UniformEllipticFamily n) (s : SmallParameter W.radius) :
    Module.End ℝ (SmoothTest Ω) :=
  fullCoefficientTestAdjoint (s : ℝ) (W.coefficient s) (W.smooth s)

theorem familyTest_pairing_adjoint (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (ξ φ : SmoothTest Ω) :
    pairing (familyTestOperator W s ξ) φ = pairing ξ (familyTestAdjoint W s φ) :=
  fullCoefficientTest_formalAdjoint (s : ℝ) (W.coefficient s) (W.smooth s) ξ φ

theorem familyAdjointEquation_of_family_test_equation (W : UniformEllipticFamily n)
    (s : SmallParameter W.radius) (u f : LocalL2 Ω)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x, u x * familyTestAdjoint W s φ x ∂volume.restrict (Ω : Set (Space n))) =
        ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n))) :
    FamilyAdjointEquation W s u f :=
  familyAdjointEquation_of_actual_adjoint W s (familyTestOperator W s) (familyTestAdjoint W s)
    (fun _ _ _ ↦ rfl) (familyTest_pairing_adjoint W s) u f heq

theorem familyTestAdjoint_eq_of_actual_operator (W : UniformEllipticFamily n)
    (s : SmallParameter W.radius) (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω, familyTestOperator W s ξ x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (φ : SmoothTest Ω) : familyTestAdjoint W s φ = Pstar φ :=
  fullCoefficientTestAdjoint_eq_any (s : ℝ) (W.coefficient s) (W.smooth s) T Pstar hT hPstar φ

end WeightedCalderon.Friedrichs
