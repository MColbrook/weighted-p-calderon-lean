module

public import WeakProblem
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Actual compact test operators and their integration-by-parts form

Differentiation and smooth multiplication preserve the actual C∞ test
space in the source coordinate domain. The pairing is the literal real
Lebesgue integral; every product is proved integrable. The derivative is
formally skew and real multiplication is formally symmetric.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def derivative (v : Space n) : SmoothTest Ω →L[ℝ] SmoothTest Ω :=
  TestFunction.lineDerivCLM ℝ v

theorem derivative_apply (v : Space n) (φ : SmoothTest Ω) (x : Space n) :
    derivative v φ x = fderiv ℝ (φ : Space n → ℝ) x v := by
  change (TestFunction.lineDerivCLM ℝ v φ : SmoothTest Ω) x = _
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

def multiplier (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω where
  toFun φ :=
    { toFun := fun x => a x * φ x
      contDiff' := ha.mul φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport.mul_left
      tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset }
  map_add' φ ψ := by
    ext x
    change a x * (φ x + ψ x) = a x * φ x + a x * ψ x
    ring
  map_smul' c φ := by
    ext x
    change a x * (c * φ x) = c * (a x * φ x)
    ring

@[simp] theorem multiplier_apply (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (φ : SmoothTest Ω) (x : Space n) : multiplier a ha φ x = a x * φ x := rfl

def pairing (φ ψ : SmoothTest Ω) : ℝ := ∫ x : Space n, φ x * ψ x

theorem pairing_integrable (φ ψ : SmoothTest Ω) :
    Integrable (fun x : Space n => φ x * ψ x) volume :=
  (φ.continuous.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left

theorem pairing_symm (φ ψ : SmoothTest Ω) : pairing φ ψ = pairing ψ φ := by
  unfold pairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem pairing_self_nonneg (φ : SmoothTest Ω) : 0 ≤ pairing φ φ :=
  integral_nonneg (fun x => mul_self_nonneg (φ x))

/-- Genuine compact-support integration by parts on Lebesgue space. -/
theorem pairing_derivative (v : Space n) (φ ψ : SmoothTest Ω) :
    pairing φ (derivative v ψ) = -pairing (derivative v φ) ψ := by
  have hleft : Integrable
      (fun x : Space n => fderiv ℝ (φ : Space n → ℝ) x v * ψ x) volume := by
    simpa only [derivative_apply] using pairing_integrable (derivative v φ) ψ
  have hright : Integrable
      (fun x : Space n => φ x * fderiv ℝ (ψ : Space n → ℝ) x v) volume := by
    simpa only [derivative_apply] using pairing_integrable φ (derivative v ψ)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space n))) (f := (φ : Space n → ℝ))
    (g := (ψ : Space n → ℝ)) (v := v) hleft hright (pairing_integrable φ ψ)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x _ => ψ.contDiff.differentiable (by simp) x)
  simpa only [pairing, derivative_apply] using h

theorem pairing_multiplier (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (φ ψ : SmoothTest Ω) :
    pairing (multiplier a ha φ) ψ = pairing φ (multiplier a ha ψ) := by
  unfold pairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [multiplier_apply]; ring)

end

end WeightedCalderon.CompactTest
