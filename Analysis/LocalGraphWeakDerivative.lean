module
public import SupportedExteriorSobolev

/-! A genuine graph-space locality principle using compact test functions.
For each test, an actual H1 field supplies all weak coordinates on its
closed support; the resulting integration-by-parts identity is proved.
New proof: Codex AI; pinned graph/weak derivative
definitions and Mathlib integration are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : ℕ}

theorem isWkpOn_of_actual_test_witness
    (A : Opens (ℝ^n)) (hAb : Bornology.IsBounded (A : Set (ℝ^n)))
    (u : WkpAmbientOn n 1 2 (A : Set (ℝ^n)))
    (hw : ∀ (φ : 𝓓((⊤ : Opens (ℝ^n)),ℝ)), tsupport φ.toFun ⊆ A →
      ∃ v : HkSpaceOn n 1 (A : Set (ℝ^n)),
        ∀ a : DerivIndex n 1, ∀ᵐ x ∂domainMeasure n (A : Set (ℝ^n)),
          x ∈ tsupport φ.toFun → (u a : ℝ^n → ℝ) x =
            (((v : WkpAmbientOn n 1 2 (A : Set (ℝ^n))) a) : ℝ^n → ℝ) x) :
    IsWkpOn u := by
  letI : IsFiniteMeasure (domainMeasure n (A : Set (ℝ^n))) :=
    isFiniteMeasure_domainMeasure_of_isBounded hAb
  have hi (a : DerivIndex n 1) :
      LocallyIntegrableOn (u a : ℝ^n → ℝ) (A : Set (ℝ^n)) volume := by
    have hf : IntegrableOn (u a : ℝ^n → ℝ) (A : Set (ℝ^n)) volume :=
      MemLp.integrable (by norm_num : 1 ≤ (2 : ENNReal)) (Lp.memLp (u a))
    exact hf.locallyIntegrableOn
  intro a
  refine ⟨hi (baseIndex n 1),hi a,?_⟩
  intro φ hφ
  obtain ⟨v,hv⟩ := hw φ hφ
  have hleft :
      (∫ x, (u (baseIndex n 1) : ℝ^n → ℝ) x *
        PDE.iteratedPartialDeriv a.toList φ.toFun x ∂domainMeasure n (A : Set (ℝ^n))) =
      ∫ x, (((v : WkpAmbientOn n 1 2 (A : Set (ℝ^n))) (baseIndex n 1)) : ℝ^n → ℝ) x *
        PDE.iteratedPartialDeriv a.toList φ.toFun x ∂domainMeasure n (A : Set (ℝ^n)) := by
    apply integral_congr_ae
    filter_upwards [hv (baseIndex n 1)] with x hx
    by_cases hs : x ∈ tsupport φ.toFun
    · rw [hx hs]
    · have hd : PDE.iteratedPartialDeriv a.toList φ.toFun x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hs (tsupport_iteratedPartialDeriv_subset_tsupport a.toList φ.toFun h)
      rw [hd,mul_zero,mul_zero]
  have hright :
      (∫ x, (u a : ℝ^n → ℝ) x * φ.toFun x ∂domainMeasure n (A : Set (ℝ^n))) =
      ∫ x, (((v : WkpAmbientOn n 1 2 (A : Set (ℝ^n))) a) : ℝ^n → ℝ) x *
        φ.toFun x ∂domainMeasure n (A : Set (ℝ^n)) := by
    apply integral_congr_ae
    filter_upwards [hv a] with x hx
    by_cases hs : x ∈ tsupport φ.toFun
    · rw [hx hs]
    · rw [image_eq_zero_of_notMem_tsupport hs,mul_zero,mul_zero]
  rw [hleft,hright]
  exact v.property a φ hφ

end WeightedCalderon.PhysicalExterior
