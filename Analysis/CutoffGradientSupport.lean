module

public import CompactScalarSobolevMultiplier
public import RegularTensorMultiplier

/-! Actual support of localized Sobolev gradients and removal of the auxiliary
regular tensor cutoff. The auxiliary cutoff is the literal indicator of the
actual regular window; its measurability and bound are proved. No support or
collar estimate is a structure field. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
  (P : ENNReal) [Fact (1 ≤ P)]

theorem compactScalarMultiplier_gradient_zero_ae (χ : Space n → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (U : WkpSpaceOn n 1 P (Ω : Set (Space n))) :
    ∀ᵐ x ∂domainMeasure Ω, x ∉ tsupport χ →
      wkpGradientCLM (compactScalarSobolevMultiplier Ω P χ hχ hχc U) x = 0 := by
  filter_upwards [compactScalarSobolevMultiplier_zero_ae Ω P χ hχ hχc U,
    wkpGradientCLM_apply_ae (compactScalarSobolevMultiplier Ω P χ hχ hχc U)] with x hz hg hx
  ext i
  exact (hg i).trans (hz hx (singleDerivIndex n i))

theorem cutoffTensor_eq_tensor_localized_gradient (p : ℝ) (κ γ : Space n → ℝ)
    (a : Space n → Space n) (χ : Space n → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hκ : ∀ x ∈ tsupport χ, κ x = 1)
    (U : WkpSpaceOn n 1 P (Ω : Set (Space n))) :
    (fun x => κ x • tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (compactScalarSobolevMultiplier Ω P χ hχ hχc U) x)) =ᵐ[domainMeasure Ω]
      (fun x => tensorSqrt p (γ x) (a x)
        (wkpGradientCLM (compactScalarSobolevMultiplier Ω P χ hχ hχc U) x)) := by
  filter_upwards [compactScalarMultiplier_gradient_zero_ae Ω P χ hχ hχc U] with x hz
  by_cases hx : x ∈ tsupport χ
  · rw [hκ x hx, one_smul]
  · rw [hz hx, map_zero, smul_zero]

def regularIndicator (δ : ℝ) (a : Space n → Space n) : Space n → ℝ :=
  {x | δ ≤ ‖a x‖}.indicator (fun _ => 1)

omit [Fact (1 ≤ P)] in
theorem regularIndicator_aestronglyMeasurable (δ : ℝ) (a : Space n → Space n)
    (ham : AEStronglyMeasurable a (domainMeasure Ω)) :
    AEStronglyMeasurable (regularIndicator δ a) (domainMeasure Ω) := by
  exact aestronglyMeasurable_const.indicator₀
    (nullMeasurableSet_le aemeasurable_const ham.norm.aemeasurable)

omit [Fact (1 ≤ P)] in
theorem regularIndicator_abs_le_one (δ : ℝ) (a : Space n → Space n) (x : Space n) :
    |regularIndicator δ a x| ≤ 1 := by
  by_cases hx : δ ≤ ‖a x‖
  · unfold regularIndicator
    rw [indicator_of_mem (show x ∈ {y | δ ≤ ‖a y‖} from hx)]
    norm_num
  · unfold regularIndicator
    rw [indicator_of_notMem (show x ∉ {y | δ ≤ ‖a y‖} from hx)]
    norm_num

omit [Fact (1 ≤ P)] in
theorem regularIndicator_window (δ : ℝ) (a : Space n → Space n) (x : Space n) :
    regularIndicator δ a x = 0 ∨ δ ≤ ‖a x‖ := by
  by_cases hx : δ ≤ ‖a x‖
  · exact Or.inr hx
  · left
    unfold regularIndicator
    exact indicator_of_notMem (show x ∉ {y | δ ≤ ‖a y‖} from hx) _

omit [Fact (1 ≤ P)] in
theorem regularIndicator_eq_one_on_support (δ : ℝ) (a : Space n → Space n) (χ : Space n → ℝ)
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) :
    ∀ x ∈ tsupport χ, regularIndicator δ a x = 1 := by
  intro x hx
  unfold regularIndicator
  exact indicator_of_mem (show x ∈ {y | δ ≤ ‖a y‖} from hwindow x hx) (fun _ => (1 : ℝ))

end WeightedCalderon.WeakProblem

end
