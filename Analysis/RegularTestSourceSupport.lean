module

public import RegularTestSources

/-! True support and regional AE identities for actual compact-test L2
source classes. These are direct consequences of the genuine source
embedding and actual support, not inverse/source-solution certificates.
Author: Codex AI; reuses the actual regular test
source embedding of Codex AI and Mathlib restriction. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology

 theorem regularTestSource_supported_of_tsupport_subset
    {n : ℕ} (Ω R : TopologicalSpace.Opens (Space n))
    (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (hRΩ : (R : Set (Space n)) ⊆ (Ω : Set (Space n)))
    (K : Set (Space n)) (φ : SmoothTest R) (hφK : tsupport (φ : Space n → ℝ) ⊆ K) :
    ∀ᵐ x ∂domainMeasure Ω, x ∉ K → regularTestSource Ω R hΩb hRΩ φ x = 0 := by
  filter_upwards [regularTestSource_ae Ω R hΩb hRΩ φ] with x hx hxK
  rw [hx,image_eq_zero_of_notMem_tsupport (fun ht ↦ hxK (hφK ht))]

 theorem regularTestSource_ae_on_region
    {n : ℕ} (Ω R : TopologicalSpace.Opens (Space n))
    (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (hRΩ : (R : Set (Space n)) ⊆ (Ω : Set (Space n))) (φ : SmoothTest R) :
    (regularTestSource Ω R hΩb hRΩ φ : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (R : Set (Space n))] φ :=
  ae_mono (SobolevSpace.GraphSpace.domainMeasure_le hRΩ) (regularTestSource_ae Ω R hΩb hRΩ φ)

end WeightedCalderon.GreenSource
