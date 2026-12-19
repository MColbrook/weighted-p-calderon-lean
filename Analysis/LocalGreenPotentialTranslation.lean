module

public import LocalGreenSourceTranslation

/-! Genuine inverse source transport, linear equivalence and transport of the
actual all-compact-source smoothness property. This closes the translation
input needed to apply coordinate-zero jet results at an arbitrary point.
No translated-smoothness, source or test-surjectivity certificate is supplied.
Author: Codex AI. Reuses the proved actual translation
identities and pinned Mathlib linear-map/extensionality calculus. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open CalderonN (X MetricField SmoothMetric GreenGerm)
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => X (m+1)

/-- Actual fixed-support smooth sources are linearly equivalent under translation. -/
def translateSourceTestEquiv (c : Y) (K : Compacts Y) :
    𝓓_{K}(Y,ℝ) ≃ₗ[ℝ] 𝓓_{translatedSourceCompact c K}(Y,ℝ) where
  toFun := translateSourceTest c K
  invFun := untranslateSourceTest c K
  left_inv := untranslate_translateSourceTest c K
  right_inv := translate_untranslateSourceTest c K
  map_add' f h := by ext x; rfl
  map_smul' t f := by ext x; rfl

theorem translatedSourceCompact_neg_cancel (c : Y) (K : Compacts Y) :
    translatedSourceCompact c (translatedSourceCompact (-c) K) = K := by
  ext x
  rw [mem_translatedSourceCompact,mem_translatedSourceCompact]
  simp only [neg_add_cancel_left]

/-- Every actual compact-source smooth potential remains smooth after recentering.
The unshifted source is constructed on the actual forward-translated compact. -/
theorem metricCompactPotentials_smooth_translate
    (c : Y) {U : Set Y} (g : MetricField (m+1)) (G : Y × Y → ℝ)
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ U →
      ∀ f : 𝓓_{K}(Y,ℝ),
        ContDiffOn ℝ ∞ (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U) :
    ∀ (K : Compacts Y), (K : Set Y) ⊆ (c+·) ⁻¹' U →
      ∀ f : 𝓓_{K}(Y,ℝ),
        ContDiffOn ℝ ∞
          (compactKernelPotential K
            (metricVolumeTransposeKernel (fun y => g (c+y))
              (fun z => G (c+z.1,c+z.2))) f)
          ((c+·) ⁻¹' U) := by
  intro K hK f
  let L := translatedSourceCompact (-c) K
  let F := translateSourceTest (-c) K f
  have hLU : (L : Set Y) ⊆ U := by
    intro x hx
    have hh := hK ((mem_translatedSourceCompact (-c) K x).mp hx)
    change c+(-c+x) ∈ U at hh
    simpa only [add_neg_cancel_left] using hh
  have hP := hSmooth L hLU F
  have heq :
      compactKernelPotential K
        (metricVolumeTransposeKernel (fun y => g (c+y))
          (fun z => G (c+z.1,c+z.2))) f =
      fun x => compactKernelPotential L (metricVolumeTransposeKernel g G) F (c+x) := by
    funext x
    have hcarrier :
        compactKernelPotential K
          (metricVolumeTransposeKernel (fun y => g (c+y))
            (fun z => G (c+z.1,c+z.2))) f x =
        compactKernelPotential (translatedSourceCompact c L)
          (metricVolumeTransposeKernel (fun y => g (c+y))
            (fun z => G (c+z.1,c+z.2))) (translateSourceTest c L F) x := by
      rw [compact_kernel_potential_eq_integral,compact_kernel_potential_eq_integral]
      apply integral_congr_ae
      filter_upwards with y
      change _ * f y = _ * f (-c+(c+y))
      simp only [neg_add_cancel_left]
    exact hcarrier.trans (metricCompactPotential_translate c L g G F x)
  rw [heq]
  exact hP.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)

end WeightedCalderon.GreenSource
end
