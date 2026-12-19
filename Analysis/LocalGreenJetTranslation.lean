module

public import LocalGreenSourceTranslation

/-! Actual second jets and metric Laplace functionals under a translation.
The source/potential transport is the genuine unit-Jacobian integral identity
proved in LocalGreenSourceTranslation. Pinned BSD-3-Clause OpenAICalderon
ChartTranslation supplies actual Hessian transport; first derivatives follow
from the actual Fréchet chain rule. No formal jet-translation certificate.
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

theorem smoothSecondJet_translate
    (c x : Y) {U : Set Y} (hU : IsOpen U) (hx : c+x ∈ U)
    (f : Y → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    CalderonPatch.smoothSecondJet
      (hU.preimage (continuous_const.add continuous_id)) hx
      (fun y => f (c+y))
      (hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy => hy)) =
    CalderonPatch.smoothSecondJet hU hx f hf := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Subtype.ext ?_))
  · change CalderonN.coordDeriv i (fun y => f (c+y)) x =
      CalderonN.coordDeriv i f (c+x)
    unfold CalderonN.coordDeriv
    rw [fderiv_comp_add_left]
  · exact CalderonPatch.hessian_translate c x f

theorem laplaceOnSecondJet_translate (c x : Y) (g : MetricField (m+1)) :
    CalderonPatch.laplaceOnSecondJet (fun y => g (c+y)) x =
      CalderonPatch.laplaceOnSecondJet g (c+x) := by
  have hc (i j k : CalderonN.I (m+1)) :
      CalderonN.coordDeriv k (fun y => g (c+y) i j) x =
      CalderonN.coordDeriv k (fun y => g y i j) (c+x) := by
    let fij : Y → ℝ := fun y => g y i j
    change CalderonN.coordDeriv k (fun y => fij (c+y)) x = CalderonN.coordDeriv k fij (c+x)
    unfold CalderonN.coordDeriv
    rw [fderiv_comp_add_left]
  apply LinearMap.ext
  intro v
  rw [CalderonPatch.laplaceOnSecondJet_apply,CalderonPatch.laplaceOnSecondJet_apply]
  simp only [CalderonN.christoffel,hc]

theorem metricCompactPotential_smooth_translate
    (c : Y) (K : Compacts Y) (g : MetricField (m+1)) (G : Y × Y → ℝ)
    (f : 𝓓_{K}(Y,ℝ)) {U : Set Y}
    (hP : ContDiffOn ℝ ∞ (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U) :
    ContDiffOn ℝ ∞
      (compactKernelPotential (translatedSourceCompact c K)
        (metricVolumeTransposeKernel (fun y => g (c+y))
          (fun z => G (c+z.1,c+z.2))) (translateSourceTest c K f))
      ((c+·) ⁻¹' U) := by
  have heq :
      compactKernelPotential (translatedSourceCompact c K)
        (metricVolumeTransposeKernel (fun y => g (c+y))
          (fun z => G (c+z.1,c+z.2))) (translateSourceTest c K f) =
      fun x => compactKernelPotential K (metricVolumeTransposeKernel g G) f (c+x) :=
    funext (metricCompactPotential_translate c K g G f)
  rw [heq]
  exact hP.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)

theorem metricCompactPotential_secondJet_translate
    (c x : Y) (K : Compacts Y) (g : MetricField (m+1)) (G : Y × Y → ℝ)
    (f : 𝓓_{K}(Y,ℝ)) {U : Set Y} (hU : IsOpen U) (hx : c+x ∈ U)
    (hP : ContDiffOn ℝ ∞ (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U) :
    CalderonPatch.smoothSecondJet
      (hU.preimage (continuous_const.add continuous_id)) hx
      (compactKernelPotential (translatedSourceCompact c K)
        (metricVolumeTransposeKernel (fun y => g (c+y))
          (fun z => G (c+z.1,c+z.2))) (translateSourceTest c K f))
      (metricCompactPotential_smooth_translate c K g G f hP) =
    CalderonPatch.smoothSecondJet hU hx
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) hP := by
  let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
  have hcP : ContDiffOn ℝ ∞ (fun y => P (c+y)) ((c+·) ⁻¹' U) :=
    hP.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy => hy)
  have heq : compactKernelPotential (translatedSourceCompact c K)
      (metricVolumeTransposeKernel (fun y => g (c+y))
        (fun z => G (c+z.1,c+z.2))) (translateSourceTest c K f)
      =ᶠ[𝓝 x] (fun y => P (c+y)) :=
    Eventually.of_forall (metricCompactPotential_translate c K g G f)
  exact (CalderonPatch.smoothSecondJet_congr_germ
    (hU.preimage (continuous_const.add continuous_id))
    (hU.preimage (continuous_const.add continuous_id)) hx hx
    (metricCompactPotential_smooth_translate c K g G f hP) hcP heq).trans
      (smoothSecondJet_translate c x hU hx P hP)

end WeightedCalderon.GreenSource
end
