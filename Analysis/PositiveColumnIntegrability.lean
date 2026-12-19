module

public import PositiveSourceResidual
public import NonnegativeIntegralLimit

/-! Positive compact-source functionals and true off-pole representation
imply column L1 integrability across the pole. The proof uses constructed
Euclidean cutoffs, positivity/linearity and actual Fatou; no pole L2 or
native inverse certificate is assumed. This abstracts the already checked
uniform local argument for the actual singular application. The abstract
functional/representation premises are discharged by that source PDE.
Strategy attribution: Cârstea/Oksanen, OpenAI Calderon GreenColumnIntegrability,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause; new compact-source
Euclidean assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology

 theorem positive_column_integrable_mul_test {n : ℕ}
    (R : TopologicalSpace.Opens (Space n)) (μ : Measure (Space n))
    (q : Space n) (hq : q ∈ R) (g : Space n → ℝ)
    (hgm : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (hgq : g q = 0)
    (L : SmoothTest R →ₗ[ℝ] ℝ)
    (hL : ∀ φ : SmoothTest R, (∀ x ∈ R, 0 ≤ φ x) → 0 ≤ L φ)
    (haway : ∀ φ : SmoothTest R, q ∉ tsupport (φ : Space n → ℝ) →
      Integrable (fun y => g y * φ y) μ ∧ (∫ y, g y * φ y ∂μ) = L φ)
    (χ : SmoothTest R) (hχ : ∀ y, 0 ≤ χ y) :
    Integrable (fun y => g y * χ y) μ ∧ (∫ y, g y * χ y ∂μ) ≤ L χ := by
  obtain ⟨β,hβ,hβc,hβR,hβrange,hβone,hβsmall,hβzero⟩ :=
    exists_euclidean_pole_cutoffs (R : Set (Space n)) R.isOpen q hq
  let φ (k : ℕ) := smoothTestMul (fun y => 1-β k y) (contDiff_const.sub (hβ k)) χ
  have hφpos (k : ℕ) (y : Space n) : 0 ≤ φ k y :=
    mul_nonneg (sub_nonneg.mpr (hβrange k y).2) (hχ y)
  have hφle (k : ℕ) (y : Space n) : φ k y ≤ χ y := by
    change (1-β k y)*χ y ≤ χ y
    calc
      _ ≤ 1 * χ y := mul_le_mul_of_nonneg_right (sub_le_self 1 (hβrange k y).1) (hχ y)
      _ = _ := one_mul _
  have hcheck (k : ℕ) : Integrable (fun y => g y * φ k y) μ ∧
      (∫ y, g y * φ k y ∂μ) ≤ L χ := by
    have hqφ : q ∉ tsupport (φ k : Space n → ℝ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hβone k] with y hy
      change (1-β k y)*χ y = 0
      rw [hy,sub_self,zero_mul]
    have h := haway (φ k) hqφ
    have horder := hL (χ-φ k) (fun y _ => sub_nonneg.mpr (hφle k y))
    rw [map_sub] at horder
    exact ⟨h.1,h.2.trans_le (sub_nonneg.mp horder)⟩
  have hstable (y : Space n) : ∀ᶠ k : ℕ in atTop, g y * φ k y = g y * χ y := by
    by_cases hy : y = q
    · subst y
      filter_upwards with k
      rw [hgq,zero_mul,zero_mul]
    · filter_upwards [hβzero y hy] with k hk
      change g y * ((1-β k y)*χ y) = _
      rw [hk,sub_zero,one_mul]
  apply WeightedCalderon.integrable_limit_of_nonnegative_integral_bound
    (fun y => g y * χ y) (fun k y => g y * φ k y) (L χ)
    (hgm.mul χ.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => mul_nonneg (hg0 y) (hχ y))
    (fun k => (hcheck k).1) (fun k => Eventually.of_forall fun y => mul_nonneg (hg0 y) (hφpos k y))
  · exact Eventually.of_forall fun y => by
      rw [tendsto_congr' (hstable y)]
      exact tendsto_const_nhds
  · exact fun k => (hcheck k).2

end WeightedCalderon.GreenSource
end
