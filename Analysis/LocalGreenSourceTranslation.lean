module

public import LocalGreenPotentialHarmonic
public import Proof.CalderonPatch.ChartTranslation

/-! Actual compact-source transport under a Euclidean translation. The source
and its support are genuinely pulled back by the translation homeomorphism.
The true metric-volume kernel potential is transported using invariant Lebesgue
measure (unit Jacobian), with no change-of-variables or source certificate.
Reuses pinned BSD-3-Clause OpenAICalderon ChartTranslation and pinned Mathlib
compact smooth support / integral_map_equiv / map_add_left_eq_self.
Author: Codex AI. -/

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

/-- The actual translated compact carrier, by the inverse translation. -/
def translatedSourceCompact (c : Y) (K : Compacts Y) : Compacts Y :=
  ⟨(Homeomorph.addLeft c).symm '' (K : Set Y),
    K.isCompact.image (Homeomorph.addLeft c).symm.continuous⟩

theorem mem_translatedSourceCompact (c : Y) (K : Compacts Y) (x : Y) :
    x ∈ (translatedSourceCompact c K : Set Y) ↔ c+x ∈ (K : Set Y) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (Homeomorph.addLeft c) ((Homeomorph.addLeft c).symm y) ∈ (K : Set Y)
    simpa only [Homeomorph.apply_symm_apply] using hy
  · intro hx
    exact ⟨c+x,hx,(Homeomorph.addLeft c).symm_apply_apply x⟩

/-- The SAME actual source pulled back by c+x. -/
def translateSourceTest (c : Y) (K : Compacts Y) (f : 𝓓_{K}(Y,ℝ)) :
    𝓓_{translatedSourceCompact c K}(Y,ℝ) :=
  ⟨fun x => f (c+x),
    f.contDiff.comp (contDiff_const.add contDiff_id),
    fun x hx => image_eq_zero_of_notMem_tsupport
      (fun hf => hx ((mem_translatedSourceCompact c K x).mpr (f.tsupport_subset hf)))⟩

@[simp] theorem translateSourceTest_apply
    (c : Y) (K : Compacts Y) (f : 𝓓_{K}(Y,ℝ)) (x : Y) :
    translateSourceTest c K f x = f (c+x) := rfl

/-- The genuine inverse source transport, on the ORIGINAL compact carrier. -/
def untranslateSourceTest (c : Y) (K : Compacts Y)
    (f : 𝓓_{translatedSourceCompact c K}(Y,ℝ)) : 𝓓_{K}(Y,ℝ) :=
  ⟨fun x => f ((Homeomorph.addLeft c).symm x),
    f.contDiff.comp (contDiff_const.add contDiff_id),
    fun x hx => image_eq_zero_of_notMem_tsupport (by
      intro hf
      have hh := (mem_translatedSourceCompact c K ((Homeomorph.addLeft c).symm x)).mp
        (f.tsupport_subset hf)
      exact hx (by
        change (Homeomorph.addLeft c) ((Homeomorph.addLeft c).symm x) ∈ (K : Set Y) at hh
        simpa only [Homeomorph.apply_symm_apply] using hh))⟩

@[simp] theorem untranslateSourceTest_apply
    (c : Y) (K : Compacts Y) (f : 𝓓_{translatedSourceCompact c K}(Y,ℝ)) (x : Y) :
    untranslateSourceTest c K f x = f ((Homeomorph.addLeft c).symm x) := rfl

theorem untranslate_translateSourceTest
    (c : Y) (K : Compacts Y) (f : 𝓓_{K}(Y,ℝ)) :
    untranslateSourceTest c K (translateSourceTest c K f) = f := by
  ext x
  change f ((Homeomorph.addLeft c) ((Homeomorph.addLeft c).symm x)) = f x
  rw [Homeomorph.apply_symm_apply]

theorem translate_untranslateSourceTest
    (c : Y) (K : Compacts Y) (f : 𝓓_{translatedSourceCompact c K}(Y,ℝ)) :
    translateSourceTest c K (untranslateSourceTest c K f) = f := by
  ext x
  change f ((Homeomorph.addLeft c).symm ((Homeomorph.addLeft c) x)) = f x
  rw [Homeomorph.symm_apply_apply]

theorem translatedSourceCompact_subset
    (c : Y) (K : Compacts Y) {U : Set Y} (hKU : (K : Set Y) ⊆ U) :
    (translatedSourceCompact c K : Set Y) ⊆ (c+·) ⁻¹' U :=
  fun x hx => hKU ((mem_translatedSourceCompact c K x).mp hx)

theorem translateSourceTest_tsupport
    (c : Y) (K : Compacts Y) (f : 𝓓_{K}(Y,ℝ)) :
    tsupport (translateSourceTest c K f : Y → ℝ) = (c+·) ⁻¹' tsupport (f : Y → ℝ) := by
  change tsupport ((f : Y → ℝ) ∘ Homeomorph.addLeft c) = _
  exact tsupport_comp_eq_preimage f (Homeomorph.addLeft c)

/-- Actual metric-potential covariance with invariant Lebesgue measure.
It holds without an integrability premise since Bochner integrals themselves
are transported by the measurable translation equivalence. -/
theorem metricCompactPotential_translate
    (c : Y) (K : Compacts Y) (g : MetricField (m+1))
    (G : Y × Y → ℝ) (f : 𝓓_{K}(Y,ℝ)) (x : Y) :
    compactKernelPotential (translatedSourceCompact c K)
      (metricVolumeTransposeKernel (fun y => g (c+y))
        (fun z => G (c+z.1,c+z.2))) (translateSourceTest c K f) x =
    compactKernelPotential K (metricVolumeTransposeKernel g G) f (c+x) := by
  rw [compact_kernel_potential_eq_integral,compact_kernel_potential_eq_integral]
  let e := (Homeomorph.addLeft c).toMeasurableEquiv
  let H : Y → ℝ := fun y => (G (y,c+x) * CalderonN.chartVolume g y) * f y
  have hm : (volume : Measure Y).map e = volume := map_add_left_eq_self volume c
  have hi := integral_map_equiv (μ := (volume : Measure Y)) e H
  rw [hm] at hi
  exact hi.symm

end WeightedCalderon.GreenSource
end
