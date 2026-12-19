module

public import CompactSecondJetAt

/-! Arbitrary-point point-supported inverse criterion, obtained by genuine
continuous translations of compact tests. Reuses the pinned BSD-3-Clause
OpenAICalderon PointLaplaceOrder and its point-supported elliptic order proof;
it does not assume an order bound or a desired annihilator conclusion.
Author: Codex AI. -/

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

theorem compactSecondJetAt_eq_smoothSecondJet (q : Y) {K : Compacts Y}
    {U : Set Y} (hU : IsOpen U) (hq : q ∈ U) (f : 𝓓_{K}(Y, ℝ)) :
    compactSecondJetAt q f =
      CalderonPatch.smoothSecondJet hU hq f f.contDiff.contDiffOn :=
  CalderonPatch.smoothSecondJet_congr_germ isOpen_univ hU (mem_univ q) hq
    f.contDiff.contDiffOn f.contDiff.contDiffOn Filter.EventuallyEq.rfl

/-- A genuine continuous, q-supported inverse of a full second-jet functional
forces that functional to be a multiple of the original metric Laplacian at q. -/
theorem annihilator_eq_laplace_of_pointSupported_inverseAt
    (q : Y) {U : Set Y} (hU : IsOpen U) {K : Compacts Y}
    (hK : (K : Set Y) ⊆ U) (hKq : (K : Set Y) ∈ 𝓝 q)
    {g : MetricField (m+1)} (hg : SmoothMetric U g)
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
    (W : 𝓓_{K}(Y, ℝ) →L[ℝ] ℝ)
    (hW : ∀ f : 𝓓_{K}(Y, ℝ), (f : Y → ℝ) =ᶠ[𝓝 q] 0 → W f = 0)
    (hInverse : ∀ f, W (CalderonPatch.compactLaplace hU hK hg f) =
      D (compactSecondJetAt q f)) :
    ∃ c : ℝ, D = c • CalderonPatch.laplaceOnSecondJet g q := by
  let U0 : Set Y := (q+·) ⁻¹' U
  have hU0 : IsOpen U0 := hU.preimage (continuous_const.add continuous_id)
  have hK0 : (translatedSourceCompact q K : Set Y) ⊆ U0 :=
    translatedSourceCompact_subset q K hK
  have hg0 : SmoothMetric U0 (fun x => g (q+x)) :=
    CalderonPatch.smoothMetric_translate hg q
  let W0 : 𝓓_{translatedSourceCompact q K}(Y, ℝ) →L[ℝ] ℝ :=
    W.comp (untranslateSourceTestCLM q K)
  have hw0 : ∀ f : 𝓓_{translatedSourceCompact q K}(Y, ℝ),
      (f : Y → ℝ) =ᶠ[𝓝 (0 : Y)] 0 → W0 f = 0 := by
    intro f hf
    change W (untranslateSourceTestCLM q K f) = 0
    rw [untranslateSourceTestCLM_eq]
    apply hW
    have ht : Tendsto (Homeomorph.addLeft q).symm (𝓝 q) (𝓝 (0 : Y)) := by
      have hh := (Homeomorph.addLeft q).symm.continuous.tendsto q
      have hzero : (Homeomorph.addLeft q).symm q = 0 := by
        apply (Homeomorph.addLeft q).injective
        rw [Homeomorph.apply_symm_apply]
        change q = q+0
        rw [add_zero]
      rw [hzero] at hh
      exact hh
    filter_upwards [hf.comp_tendsto ht] with x hx
    exact hx
  have hi0 : ∀ f, W0 (CalderonPatch.compactLaplace hU0 hK0 hg0 f) =
      D (CalderonPatch.compactSecondJet f) := by
    intro f
    change W (untranslateSourceTestCLM q K
      (CalderonPatch.compactLaplace hU0 hK0 hg0 f)) = _
    rw [untranslateSourceTestCLM_eq, compactLaplace_untranslate q hU hK hg, hInverse,
      compactSecondJetAt_untranslate]
  obtain ⟨c, hc⟩ := CalderonPatch.annihilator_eq_laplace_of_pointSupported_inverse
    hU0 hK0 (translatedSourceCompact_mem_nhds q K hKq) hg0 D W0 hw0 hi0
  refine ⟨c, ?_⟩
  simpa only [laplaceOnSecondJet_translate, add_zero] using hc

/-- The actual source-jet range criterion at any point, with the point support
and inverse laws explicitly required of genuine continuous test functionals. -/
theorem range_sourceSecondJet_of_pointSupported_inversesAt
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (q : Y) {U : Set Y} (hU : IsOpen U) {K : Compacts Y}
    (hK : (K : Set Y) ⊆ U) (hKq : (K : Set Y) ∈ 𝓝 q)
    {g : MetricField (m+1)} (hg : SmoothMetric U g)
    (J : F →ₗ[ℝ] CalderonPatch.ScalarSecondJet (m+1))
    (hH : ∀ f, CalderonPatch.laplaceOnSecondJet g q (J f) = 0)
    (hDual : ∀ D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ,
      (∀ f, D (J f) = 0) →
      ∃ W : 𝓓_{K}(Y, ℝ) →L[ℝ] ℝ,
        (∀ f : 𝓓_{K}(Y, ℝ), (f : Y → ℝ) =ᶠ[𝓝 q] 0 → W f = 0) ∧
        ∀ f, W (CalderonPatch.compactLaplace hU hK hg f) = D (compactSecondJetAt q f)) :
    J.range = (CalderonPatch.laplaceOnSecondJet g q).ker := by
  apply CalderonPatch.range_eq_ker_of_annihilating_functionals _ J hH
  intro D hD
  obtain ⟨W, hW, hi⟩ := hDual D hD
  exact annihilator_eq_laplace_of_pointSupported_inverseAt q hU hK hKq hg D W hW hi

end WeightedCalderon.GreenSource
