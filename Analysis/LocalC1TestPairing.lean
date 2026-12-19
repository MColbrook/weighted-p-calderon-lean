module

public import C1TestPairing
public import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalToWeak

/-!
# Actual compact-test integration by parts under local C¹ regularity

This bridge reuses PDEAtlas's proved local classical-to-weak derivative
constructor, Apache-2.0, commit 5667695a5658fd715b2b0066e961f33fe056b258.
The compact-support integrability argument adapts its private
`integrable_mul_of_continuousOn_of_tsupport_subset` proof with attribution.
No regularity of the unknown outside the open test domain is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem functionPairing_integrable_on_domain (g : Space n → ℝ)
    (hg : ContinuousOn g (Ω : Set (Space n))) (φ : SmoothTest Ω) :
    Integrable (fun x : Space n => g x * φ x) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right (f := g) (g := (φ : Space n → ℝ))).trans
      (subset_tsupport (φ : Space n → ℝ)))).mp
  exact ContinuousOn.integrableOn_compact φ.hasCompactSupport
    ((hg.mono φ.tsupport_subset).mul φ.continuous.continuousOn)

theorem localC1_functionPairing_derivative (i : Fin n) (g : Space n → ℝ)
    (hg : ∀ x ∈ Ω, ContDiffAt ℝ 1 g x) (φ : SmoothTest Ω) :
    functionPairing g (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ) =
      -∫ x : Space n, coordinateDerivative i g x * φ x := by
  let φ0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) :=
    ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport, by simp⟩
  have hweak := SobolevSpace.hasWeakDerivativeOn_of_contDiffAt_one Ω.isOpen hg i
  have hw := hweak.integral_identity φ0 φ.tsupport_subset
  have hs : tsupport (PDE.partialDeriv i (φ : Space n → ℝ)) ⊆ (Ω : Set (Space n)) :=
    (tsupport_fderiv_apply_subset ℝ (f := (φ : Space n → ℝ))
      (EuclideanSpace.single i (1 : ℝ))).trans φ.tsupport_subset
  simp only [PDE.iteratedPartialDeriv, List.length_cons, List.length_nil, Nat.zero_add,
    pow_one, neg_one_mul] at hw
  rw [SobolevSpace.integral_mul_eq_global_of_tsupport_subset g _ hs,
    SobolevSpace.integral_mul_eq_global_of_tsupport_subset (PDE.partialDeriv i g)
      (φ : Space n → ℝ) φ.tsupport_subset] at hw
  simpa only [functionPairing, derivative_apply, PDE.partialDeriv, coordinateDerivative,
    EuclideanSpace.basisFun_apply, φ0] using hw

end WeightedCalderon.CompactTest
