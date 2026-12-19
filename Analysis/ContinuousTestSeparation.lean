module

public import ClassicalFluxEquation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Actual pointwise separation by compact smooth tests on an open
Euclidean region. Coefficients and functions may be arbitrary outside it;
the literal physical restricted-volume pairing is used. Mathlib's
fundamental lemma gives AE equality and full support upgrades continuous
representatives pointwise. No arbitrary extension principle is assumed.
Reuse: Mathlib and the attributed compact-test integrability lemma.
New bridge: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped Topology

variable {n : ℕ}

 theorem continuous_zero_of_compact_test_integrals
    (Ω : TopologicalSpace.Opens (Space n)) (U : Set (Space n)) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Space n))) (f : Space n → ℝ) (hf : ContinuousOn f U)
    (htest : ∀ φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space n)),
      (∫ x, f x * φ x ∂domainMeasure Ω) = 0) : ∀ x ∈ U, f x = 0 := by
  have hz : ∀ᵐ x ∂(volume : Measure (Space n)), x ∈ U → f x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hU.measurableSet)
    intro g hg hgc hgs
    let φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space n)) := ⟨g,hg,hgc,hgs⟩
    have heq : (∫ x, f x * g x ∂domainMeasure Ω) = ∫ x, f x * g x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hUΩ (hgs hs)))
      rw [hgx,mul_zero]
    have h := htest φ
    change (∫ x, f x * g x ∂domainMeasure Ω) = 0 at h
    rw [heq] at h
    simpa only [smul_eq_mul,mul_comm] using h
  have hae : f =ᵐ[(volume : Measure (Space n)).restrict U] (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' hU.measurableSet).mpr hz
  exact Measure.eqOn_open_of_ae_eq hae hU hf continuousOn_const

 theorem continuous_eq_of_compact_test_pairings
    (Ω : TopologicalSpace.Opens (Space n)) (U : Set (Space n)) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Space n))) (f g : Space n → ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (htest : ∀ φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space n)),
      (∫ x, f x * φ x ∂domainMeasure Ω) = ∫ x, g x * φ x ∂domainMeasure Ω) :
    EqOn f g U := by
  have hz : ∀ x ∈ U, (f x - g x) = 0 := by
    apply continuous_zero_of_compact_test_integrals Ω U hU hUΩ (fun x => f x - g x) (hf.sub hg)
    intro φ
    have hiF : Integrable (fun x => f x * φ x) (domainMeasure Ω) :=
      (Nonlinear.integrable_compact_test_mul_of_continuousOn U f φ hf φ.continuous
        φ.hasCompactSupport φ.tsupport_subset).restrict
    have hiG : Integrable (fun x => g x * φ x) (domainMeasure Ω) :=
      (Nonlinear.integrable_compact_test_mul_of_continuousOn U g φ hg φ.continuous
        φ.hasCompactSupport φ.tsupport_subset).restrict
    simp only [sub_mul]
    rw [integral_sub hiF hiG,htest φ,sub_self]
  exact fun x hx => sub_eq_zero.mp (hz x hx)

end WeightedCalderon.GreenSource
end
