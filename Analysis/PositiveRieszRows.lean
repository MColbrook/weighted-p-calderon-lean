module

public import SupportedL2Source
public import SmoothSourceCoherence

/-! Positivity of an actual L2 Riesz row follows from positivity of all
its pairings with nonnegative L2 sources. Actual continuous representatives
on an open Euclidean set are then pointwise nonnegative. No pole-row L2
membership is asserted across a singularity; this applies only on the
separated windows where it was genuinely proved.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem L2_nonnegative_of_positive_pairings
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : Lp ℝ 2 μ)
    (hpair : ∀ F : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ F x) →
      0 ≤ ∫ x, G x * F x ∂μ) : ∀ᵐ x ∂μ, 0 ≤ G x := by
  have hm : MemLp (fun x => ‖G x‖ - G x) 2 μ := (Lp.memLp G).norm.sub (Lp.memLp G)
  let F := hm.toLp (fun x => ‖G x‖ - G x)
  have hF : (F : X → ℝ) =ᵐ[μ] fun x => ‖G x‖ - G x := hm.coeFn_toLp
  have hpos : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hF] with x hx
    rw [hx]
    exact sub_nonneg.mpr (le_abs_self (G x))
  have hnonpos : ∀ᵐ x ∂μ, G x * F x ≤ 0 := by
    filter_upwards [hF] with x hx
    rw [hx,Real.norm_eq_abs]
    by_cases hg : 0 ≤ G x
    · rw [abs_of_nonneg hg,sub_self,mul_zero]
    · rw [abs_of_neg (lt_of_not_ge hg)]
      nlinarith [sq_nonneg (G x)]
  have hint : Integrable (fun x => G x * F x) μ := (Lp.memLp G).integrable_mul (Lp.memLp F)
  have hzero : (∫ x, G x * F x ∂μ) = 0 :=
    le_antisymm (integral_nonpos_of_ae hnonpos) (hpair F hpos)
  have hzeroNeg : (∫ x, -(G x * F x) ∂μ) = 0 := by rw [integral_neg,hzero,neg_zero]
  have hprod := (integral_eq_zero_iff_of_nonneg_ae (hnonpos.mono fun _ hx => neg_nonneg.mpr hx) hint.neg).mp hzeroNeg
  filter_upwards [hF,hprod] with x hx hz
  by_contra hg
  have hneg : G x < 0 := lt_of_not_ge hg
  have hFpos : 0 < F x := by rw [hx,Real.norm_eq_abs,abs_of_neg hneg]; linarith
  exact (mul_ne_zero hneg.ne hFpos.ne') (neg_eq_zero.mp hz)

 theorem continuous_nonnegative_of_ae {n : ℕ}
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (f : Space n → ℝ)
    (hf : ContinuousOn f Ω)
    (hae : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ f x) :
    ∀ x ∈ Ω, 0 ≤ f x := by
  have hz : (fun x => ‖f x‖ - f x) =ᵐ[SobolevSpace.domainMeasure n Ω] fun _ => 0 := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx,sub_self]
  have heq := Measure.eqOn_open_of_ae_eq hz hΩ (hf.norm.sub hf) continuousOn_const
  intro x hx
  have hnorm : ‖f x‖ - f x = 0 := heq hx
  linarith [norm_nonneg (f x)]
end WeightedCalderon.GreenSource
end
