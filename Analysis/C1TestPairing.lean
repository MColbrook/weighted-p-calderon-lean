module

public import CompactTestPairing
public import ScaledPhaseCalculus

/-!
# Actual compact-test pairing and integration by parts for C¹ unknowns

The unknown need not be smooth or compactly supported. Only the test
function is compactly supported. Every product integral and every
integration-by-parts identity is proved from actual C¹ regularity.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def functionPairing (g : Space n → ℝ) (φ : SmoothTest Ω) : ℝ :=
  ∫ x : Space n, g x * φ x

theorem functionPairing_integrable (g : Space n → ℝ) (hg : Continuous g) (φ : SmoothTest Ω) :
    Integrable (fun x : Space n => g x * φ x) volume :=
  (hg.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem C1_fderiv_apply_continuous (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (v : Space n) :
    Continuous (fun x => fderiv ℝ g x v) :=
  ((hg.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

theorem functionPairing_derivative (v : Space n) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g)
    (φ : SmoothTest Ω) :
    functionPairing g (derivative v φ) = -∫ x : Space n, (fderiv ℝ g x v) * φ x := by
  have hleft := functionPairing_integrable (fun x => fderiv ℝ g x v)
    (C1_fderiv_apply_continuous g hg v) φ
  have hright : Integrable (fun x : Space n => g x * fderiv ℝ (φ : Space n → ℝ) x v) volume := by
    simpa only [derivative_apply] using functionPairing_integrable g hg.continuous (derivative v φ)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space n))) (f := g) (g := (φ : Space n → ℝ)) (v := v)
    hleft hright (functionPairing_integrable g hg.continuous φ)
    (fun x _ => hg.differentiable (by norm_num) x)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
  simpa only [functionPairing, derivative_apply] using h

theorem functionPairing_add_right (g : Space n → ℝ) (hg : Continuous g) (φ ψ : SmoothTest Ω) :
    functionPairing g (φ + ψ) = functionPairing g φ + functionPairing g ψ := by
  simp only [functionPairing, FunLike.coe_add, Pi.add_apply, mul_add]
  exact integral_add (functionPairing_integrable g hg φ) (functionPairing_integrable g hg ψ)

theorem functionPairing_smul_right (g : Space n → ℝ) (c : ℝ) (φ : SmoothTest Ω) :
    functionPairing g (c • φ) = c * functionPairing g φ := by
  unfold functionPairing
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

theorem functionPairing_sub_right (g : Space n → ℝ) (hg : Continuous g) (φ ψ : SmoothTest Ω) :
    functionPairing g (φ - ψ) = functionPairing g φ - functionPairing g ψ := by
  simpa only [sub_eq_add_neg, ← neg_one_smul ℝ ψ, functionPairing_smul_right, neg_mul, one_mul] using
    functionPairing_add_right g hg φ (-ψ)

theorem functionPairing_sum_right {ι : Type*} (g : Space n → ℝ) (hg : Continuous g)
    (s : Finset ι) (V : ι → SmoothTest Ω) :
    functionPairing g (∑ i ∈ s, V i) = ∑ i ∈ s, functionPairing g (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [functionPairing]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, functionPairing_add_right g hg, ih]

theorem functionPairing_multiplier (g : Space n → ℝ)
    (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a) (φ : SmoothTest Ω) :
    functionPairing g (multiplier a ha φ) = functionPairing (fun x => a x * g x) φ := by
  unfold functionPairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp only [multiplier_apply]; ring

end WeightedCalderon.CompactTest
