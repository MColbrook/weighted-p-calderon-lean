module

public import NativeL2CutoffOperator
public import PerturbedModel
public import ContinuousWeakFlux

/-!
# The actual localized inverse keeps the literal physical test identity

The cutoff and zero extension are the actual L2 maps from the higher
inverse construction. On the fixed target where the cutoff is one, they
preserve the actual adjoint-tested equation. Domain extension changes
only compact-support proofs; the literal differential expressions agree.
No regularity of the unknown or PDE estimate is assumed in this bridge.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions

variable {n k : ℕ} {Ω V : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

private theorem derivative_coe_function (v : Space n) (φ : SmoothTest Ω) :
    (derivative v φ : Space n → ℝ) = fun x => fderiv ℝ (φ : Space n → ℝ) x v :=
  funext (derivative_apply v φ)

private theorem multiplier_coe_function (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (φ : SmoothTest Ω) : (multiplier a ha φ : Space n → ℝ) = fun x => a x * φ x := rfl

set_option maxHeartbeats 1500000 in
theorem perturbedProductModelFormalAdjoint_coe_congr
    (p h : ℝ) (a b : Fin n) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (q : SmoothTestCoefficients n) (φ : SmoothTest Ω) (ψ : SmoothTest V)
    (heq : (φ : Space n → ℝ) = (ψ : Space n → ℝ)) :
    (perturbedProductModelFormalAdjoint p h a b κ hκ q φ : Space n → ℝ) =
      (perturbedProductModelFormalAdjoint p h a b κ hκ q ψ : Space n → ℝ) := by
  rcases φ with ⟨f, hf, hfc, hfs⟩
  rcases ψ with ⟨g, hg, hgc, hgs⟩
  change f = g at heq
  subst g
  funext x
  simp [perturbedProductModelFormalAdjoint, productModelFormalAdjoint,
    SmoothTestCoefficients.formalAdjoint, scaledSecondOrderTestFormalAdjoint,
    transverseDiffusion, weightedSecond, fastMultiplier,
    coordinateTestDerivative_apply, derivative_apply, multiplier_apply,
    derivative_coe_function, multiplier_coe_function]

set_option maxHeartbeats 2000000 in
theorem nativeLocalizedL2Operator_perturbedModel_tested
    (hVΩ : (V : Set (Space n)) ⊆ (Ω : Set (Space n)))
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ (Ω : Set (Space n)))
    (hψone : ∀ x ∈ V, ψ.toFun x = 1)
    (p h : ℝ) (a b : Fin n) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (q : SmoothTestCoefficients n)
    (R : LocalL2 Ω →L[ℝ] LocalL2 Ω)
    (hR : ∀ f : LocalL2 Ω, ∀ φ : SmoothTest Ω,
      (∫ x : Space n, R f x *
        perturbedProductModelFormalAdjoint p h a b κ hκ q φ x
        ∂volume.restrict (Ω : Set (Space n))) =
      ∫ x : Space n, f x * φ x ∂volume.restrict (Ω : Set (Space n))) :
    ∀ F : WkpSpaceOn n k 2 Set.univ, ∀ φ : SmoothTest V,
      functionPairing
        (nativeLocalizedL2Operator Ω.isOpen.measurableSet ψ R F : Space n → ℝ)
        (perturbedProductModelFormalAdjoint p h a b κ hκ q φ) =
      functionPairing (baseRepresentative F) φ := by
  intro F φ
  let φΩ : SmoothTest Ω := ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans hVΩ⟩
  let f : LocalL2 Ω := restrictDerivLp (subset_univ (Ω : Set (Space n))) (wkpBaseCoordinateCLM F)
  have hpstar : (perturbedProductModelFormalAdjoint p h a b κ hκ q φΩ : Space n → ℝ) =
      (perturbedProductModelFormalAdjoint p h a b κ hκ q φ : Space n → ℝ) :=
    perturbedProductModelFormalAdjoint_coe_congr p h a b κ hκ q φΩ φ rfl
  have hae := nativeLocalizedL2Operator_ae Ω.isOpen.measurableSet ψ hψ R F
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hae
  have hcut : (∫ x : Space n, ψ.toFun x * R f x *
        perturbedProductModelFormalAdjoint p h a b κ hκ q φ x) =
      ∫ x : Space n, R f x * perturbedProductModelFormalAdjoint p h a b κ hκ q φ x := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change ψ.toFun x * R f x * perturbedProductModelFormalAdjoint p h a b κ hκ q φ x =
      R f x * perturbedProductModelFormalAdjoint p h a b κ hκ q φ x
    by_cases hx : x ∈ V
    · rw [hψone x hx, one_mul]
    · have hzero : perturbedProductModelFormalAdjoint p h a b κ hκ q φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hx
          ((perturbedProductModelFormalAdjoint p h a b κ hκ q φ).tsupport_subset ht))
      simp only [hzero, mul_zero]
  calc
    functionPairing
        (nativeLocalizedL2Operator Ω.isOpen.measurableSet ψ R F : Space n → ℝ)
        (perturbedProductModelFormalAdjoint p h a b κ hκ q φ) =
        ∫ x : Space n, ψ.toFun x * R f x *
          perturbedProductModelFormalAdjoint p h a b κ hκ q φ x := by
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      exact congrArg (fun z : ℝ => z * perturbedProductModelFormalAdjoint p h a b κ hκ q φ x) hx
    _ = ∫ x : Space n, R f x * perturbedProductModelFormalAdjoint p h a b κ hκ q φΩ x := by
      rw [hcut, hpstar]
    _ = ∫ x : Space n, R f x * perturbedProductModelFormalAdjoint p h a b κ hκ q φΩ x
        ∂volume.restrict (Ω : Set (Space n)) :=
      (integral_mul_eq_global_of_tsupport_subset (R f)
        (perturbedProductModelFormalAdjoint p h a b κ hκ q φΩ)
        (perturbedProductModelFormalAdjoint p h a b κ hκ q φΩ).tsupport_subset).symm
    _ = ∫ x : Space n, f x * φΩ x ∂volume.restrict (Ω : Set (Space n)) := hR f φΩ
    _ = ∫ x : Space n, baseRepresentative F x * φΩ x
        ∂volume.restrict (Ω : Set (Space n)) := by
      apply integral_congr_ae
      filter_upwards [restrictDerivLp_apply_ae
        (subset_univ (Ω : Set (Space n))) (wkpBaseCoordinateCLM F)] with x hx
      exact congrArg (fun z : ℝ => z * φΩ x) hx
    _ = functionPairing (baseRepresentative F) φ := by
      rw [integral_mul_eq_global_of_tsupport_subset (baseRepresentative F) φΩ φΩ.tsupport_subset]
      rfl


end WeightedCalderon.Nonlinear
