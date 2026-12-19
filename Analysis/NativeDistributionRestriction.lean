module

public import NativeCompactTestSource

/-! Native function distributions restrict by the actual compact-test inclusion
with precisely restricted Euclidean volume. No restriction/action equality is a
certificate. Codex AI, Mathlib support and set-integral calculus
(Apache-2.0) and the attributed genuine native test inclusion. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_compact_test_pairing_restrict
    (O Ω : Opens E) (h : O ≤ Ω) (g : E → ℝ) (φ : 𝓓(O,ℝ)) :
    (∫ x, φ x * g x ∂volume.restrict (Ω : Set E)) =
      ∫ x, φ x * g x ∂volume.restrict (O : Set E) := by
  have hz : ∀ x, x ∉ (O : Set E) → φ x * g x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport
      (fun ht => hx (φ.tsupport_subset ht)),zero_mul]
  have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ω : Set E)) hz
  simpa only [Measure.restrict_restrict O.isOpen.measurableSet,
    Set.inter_eq_left.mpr h] using hi.symm

theorem native_ofFun_restrict
    (O Ω : Opens E) (h : O ≤ Ω) (g : E → ℝ)
    (hΩ : LocallyIntegrableOn g (Ω : Set E) (volume.restrict (Ω : Set E))) :
    (Distribution.ofFun Ω g (volume.restrict (Ω : Set E)) ⊤).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O g (volume.restrict (O : Set E)) ⊤ := by
  have hO : LocallyIntegrableOn g (O : Set E) (volume.restrict (O : Set E)) :=
    (hΩ.mono_set h).mono_measure (Measure.restrict_mono_set volume h)
  ext φ
  change Distribution.ofFun Ω g (volume.restrict (Ω : Set E)) ⊤
    (TestFunction.monoCLM ℝ φ) = _
  rw [← enlargeNativeTest_eq_monoCLM h,Distribution.ofFun_apply hΩ,
    Distribution.ofFun_apply hO]
  change (∫ x, φ x • g x ∂volume.restrict (Ω : Set E)) =
    ∫ x, φ x • g x ∂volume.restrict (O : Set E)
  simpa only [smul_eq_mul] using native_compact_test_pairing_restrict O Ω h g φ

end WeightedCalderon.DistributionRegularity
end
