module

public import ContinuousTestSeparation

/-! Actual AE equality of locally L1 representatives from all genuine
compact smooth test pairings. No continuity of the representatives is
assumed. The physical restricted-volume pairing is converted to the true
global test pairing by actual support, and pinned Mathlib's fundamental
lemma gives AE equality. Codex AI. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem

 theorem locallyIntegrable_ae_eq_of_compact_test_pairings {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (V : Set (Space n)) (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Space n))) (f g : Space n → ℝ)
    (hf : LocallyIntegrableOn f V) (hg : LocallyIntegrableOn g V)
    (htest : ∀ φ : SmoothTest (⟨V,hV⟩ : TopologicalSpace.Opens (Space n)),
      (∫ x, f x * φ x ∂domainMeasure Ω) = ∫ x, g x * φ x ∂domainMeasure Ω) :
    f =ᵐ[(volume : Measure (Space n)).restrict V] g := by
  have hz : ∀ᵐ x ∂(volume : Measure (Space n)), x ∈ V → f x - g x = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    intro w hw hwc hws
    let φ : SmoothTest (⟨V,hV⟩ : TopologicalSpace.Opens (Space n)) := ⟨w,hw,hwc,hws⟩
    have hφ : (φ : Space n → ℝ) = w := rfl
    have hif : Integrable (fun x => f x * w x) (domainMeasure Ω) := by
      simpa only [smul_eq_mul,mul_comm,hφ,domainMeasure] using
        (φ.integrable_smul hf).restrict (s := (Ω : Set (Space n)))
    have hig : Integrable (fun x => g x * w x) (domainMeasure Ω) := by
      simpa only [smul_eq_mul,mul_comm,hφ,domainMeasure] using
        (φ.integrable_smul hg).restrict (s := (Ω : Set (Space n)))
    have heq : (∫ x, (f x - g x) * w x ∂domainMeasure Ω) =
        ∫ x, (f x - g x) * w x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hVΩ (hws ht))),mul_zero]
    have hzero : (∫ x, (f x - g x) * w x ∂domainMeasure Ω) = 0 := by
      simp only [sub_mul]
      have ht := htest φ
      change (∫ x, f x * w x ∂domainMeasure Ω) = ∫ x, g x * w x ∂domainMeasure Ω at ht
      rw [integral_sub hif hig,ht,sub_self]
    rw [heq] at hzero
    simpa only [smul_eq_mul,mul_comm,Pi.sub_apply] using hzero
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem hV.measurableSet] with x hx hxV
  exact sub_eq_zero.mp (hx hxV)

end WeightedCalderon.GreenSource
end
