module

public import SupportedTestTranslation
public import LocalGreenJetTranslation
public import Proof.CalderonN.AffineChart
public import Proof.CalderonPatch.PointLaplaceOrder

/-! Actual compact tests, full second jets and the chart Laplacian at an
arbitrary point. Reuses the pinned BSD-3-Clause OpenAICalderon
CompactSecondJet, PointLaplaceOrder and ChartTranslation proofs, and the
attributed source translations in LocalGreenSourceTranslation.
The translations below act on the original smooth functions and their genuine
fixed-support test topologies. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open CalderonN (X MetricField SmoothMetric)
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => X (m+1)

/-- The actual value, gradient and symmetric Hessian of a compact test at q. -/
def compactSecondJetAt (q : Y) {K : Compacts Y} (f : 𝓓_{K}(Y, ℝ)) :
    CalderonPatch.ScalarSecondJet (m+1) :=
  CalderonPatch.smoothSecondJet isOpen_univ (mem_univ q) f f.contDiff.contDiffOn

theorem compactSecondJet_translate (q : Y) (K : Compacts Y) (f : 𝓓_{K}(Y, ℝ)) :
    CalderonPatch.compactSecondJet (translateSourceTest q K f) =
      compactSecondJetAt q f := by
  have he : (translateSourceTest q K f : Y → ℝ) = fun y => f (q+y) :=
    funext (translateSourceTest_apply q K f)
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Subtype.ext ?_))
  · change f (q+0) = f q
    rw [add_zero]
  · change CalderonN.coordDeriv i (translateSourceTest q K f) 0 =
      CalderonN.coordDeriv i f q
    rw [he]
    unfold CalderonN.coordDeriv
    rw [fderiv_comp_add_left, add_zero]
  · change CalderonN.hessian (translateSourceTest q K f) 0 = CalderonN.hessian f q
    rw [he]
    simpa only [add_zero] using CalderonPatch.hessian_translate q 0 f

theorem compactSecondJetAt_untranslate (q : Y) (K : Compacts Y)
    (f : 𝓓_{translatedSourceCompact q K}(Y, ℝ)) :
    compactSecondJetAt q (untranslateSourceTest q K f) =
      CalderonPatch.compactSecondJet f := by
  have h := compactSecondJet_translate q K (untranslateSourceTest q K f)
  rw [translate_untranslateSourceTest] at h
  exact h.symm

theorem translatedSourceCompact_mem_nhds (q : Y) (K : Compacts Y)
    (hK : (K : Set Y) ∈ 𝓝 q) :
    (translatedSourceCompact q K : Set Y) ∈ 𝓝 (0 : Y) := by
  have ht : Tendsto (fun x : Y => q+x) (𝓝 0) (𝓝 q) := by
    simpa only [id_eq, add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : Y => q) (nhds (0 : Y)) (nhds q)).add
        (tendsto_id : Tendsto (fun x : Y => x) (nhds (0 : Y)) (nhds (0 : Y))))
  filter_upwards [ht hK] with x hx
  exact (mem_translatedSourceCompact q K x).mpr hx

theorem compactLaplace_translate (q : Y) {U : Set Y} (hU : IsOpen U)
    {K : Compacts Y} (hK : (K : Set Y) ⊆ U) {g : MetricField (m+1)}
    (hg : SmoothMetric U g) (f : 𝓓_{K}(Y, ℝ)) :
    translateSourceTest q K (CalderonPatch.compactLaplace hU hK hg f) =
      CalderonPatch.compactLaplace
        (hU.preimage (continuous_const.add continuous_id))
        (translatedSourceCompact_subset q K hK)
        (CalderonPatch.smoothMetric_translate hg q)
        (translateSourceTest q K f) := by
  ext x
  exact (CalderonN.laplace_translate g f q x).symm

theorem compactLaplace_untranslate (q : Y) {U : Set Y} (hU : IsOpen U)
    {K : Compacts Y} (hK : (K : Set Y) ⊆ U) {g : MetricField (m+1)}
    (hg : SmoothMetric U g) (f : 𝓓_{translatedSourceCompact q K}(Y, ℝ)) :
    untranslateSourceTest q K
      (CalderonPatch.compactLaplace
        (hU.preimage (continuous_const.add continuous_id))
        (translatedSourceCompact_subset q K hK)
        (CalderonPatch.smoothMetric_translate hg q) f) =
      CalderonPatch.compactLaplace hU hK hg (untranslateSourceTest q K f) := by
  have h := compactLaplace_translate q hU hK hg (untranslateSourceTest q K f)
  rw [translate_untranslateSourceTest] at h
  have hh := congrArg (untranslateSourceTest q K) h
  simpa only [untranslate_translateSourceTest] using hh.symm

end WeightedCalderon.GreenSource
