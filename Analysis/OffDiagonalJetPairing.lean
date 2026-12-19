module

public import OffDiagonalParameterJets
public import MetricGreenCompactInverse
public import Proof.CalderonN.FixedKernelIntegral
public import Proof.CalderonPatch.SecondJetIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual off-pole source pairing without any pole-column L1 premise, using only actual smoothness and harmonic rows derived from native Green distributions. Actual off-pole source pairing for purely local Euclidean Green parameter
jets. Genuine compact separation supplies a smooth rectangle, and the pinned
kernel-checked parameter/integral theorem differentiates the ACTUAL density-
weighted potential. Integrability is proved from compactness and actual local
harmonicity. No global manifold/Dirichlet inverse, pole-L2 row, supplied
parameter pairing or UCP premise. Dimension two is retained.
Adaptation: Codex AI from LocalGreenJetPairing by Codex AI; reuses pinned BSD-3-Clause OpenAICalderon
FixedKernelIntegral, SecondJetIntegral and OffPoleJetHarmonic, and the
separately independently reviewed root metric-potential definition. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open CalderonN (X I MetricField SmoothMetric Harmonic parameterSecondOrder)
open scoped ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => X (m+1)
variable {Ω : Set (X (m+1))} (hΩ : IsOpen Ω) {g : MetricField (m+1)}
    (hg : SmoothMetric Ω g) {G : X (m+1) × X (m+1) → ℝ} (hG : OffDiagonalHarmonicKernel Ω g G)

include hΩ hg hG in
 theorem offDiagonal_parameterSecondOrder_integral_off_pole
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (hzK : z ∉ (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ))
    (a : I (m+1) → I (m+1) → ℝ) (b : I (m+1) → ℝ) (c : ℝ) :
    let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
    ∃ V : Set Y, ∃ hV : IsOpen V, z ∈ V ∧ V ⊆ Ω ∧
      ∃ hP : ContDiffOn ℝ ∞ P V,
        Integrable (fun x => (CalderonN.chartVolume g x * f x) *
          parameterSecondOrder a b c (fun s => G (x,s)) z) ∧
        parameterSecondOrder a b c P z =
          ∫ x, (CalderonN.chartVolume g x * f x) *
            parameterSecondOrder a b c (fun s => G (x,s)) z := by
  classical
  let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
  obtain ⟨A,B,hA,hB,hKA,hzB,hAB⟩ := K.isCompact.separation_of_notMem hzK
  let U := Ω ∩ A
  let V := Ω ∩ B
  have hU : IsOpen U := hΩ.inter hA
  have hV : IsOpen V := hΩ.inter hB
  have hKU : (K : Set Y) ⊆ U := fun x hx ↦ ⟨hKΩ hx,hKA hx⟩
  have hzV : z ∈ V := ⟨hz,hzB⟩
  have hUV : U ×ˢ V ⊆ CalderonN.OffDiagonal Ω := fun q hq ↦
    ⟨hq.1.1,hq.2.1,Disjoint.ne_of_mem hAB hq.1.2 hq.2.2⟩
  have hJoint : ContDiffOn ℝ ∞ G (U ×ˢ V) := hG.1.mono hUV
  let μ : Measure Y := volume.restrict (K : Set Y)
  letI : IsFiniteMeasure μ := ⟨by
    simpa only [μ,Measure.restrict_apply_univ] using K.isCompact.measure_lt_top⟩
  have hm : MeasurableSet ((K : Set Y)ᶜ) := K.isCompact.isClosed.measurableSet.compl
  have hμ : μ (K : Set Y)ᶜ = 0 := by
    simp [μ,Measure.restrict_apply hm,Set.compl_inter_self]
  let F : Y → Y → ℝ := fun x s => (CalderonN.chartVolume g x * f x) * G (x,s)
  have hWeight : ContDiffOn ℝ ∞
      (fun x => CalderonN.chartVolume g x * f x) U :=
    ((CalderonN.contDiffOn_metric_volume hg).mono inter_subset_left).mul f.contDiff.contDiffOn
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ V) :=
    (hWeight.comp contDiffOn_fst (fun _ hx ↦ hx.1)).mul hJoint
  have hInt : ContDiffOn ℝ ∞ (fun s => ∫ x, F x s ∂μ) V :=
    contDiffOn_infty.mpr (fun k => CalderonN.contDiffOn_integral_on_compact K.isCompact
      hKU hU hV hμ k F (hF.of_le (by simp)))
  have hPfun : (fun s => ∫ x, F x s ∂μ) = P := by
    funext s
    apply integral_congr_ae
    filter_upwards with x
    change (CalderonN.chartVolume g x * f x) * G (x,s) =
      (G (x,s) * CalderonN.chartVolume g x) * f x
    ring
  rw [hPfun] at hInt
  have hJet := CalderonN.integral_parameterSecondOrder (μ := μ) K.isCompact hKU hU hV hμ
    (hF.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) a b c hzV
  rw [hPfun] at hJet
  have hFactor : (fun x => parameterSecondOrder a b c (F x) z) =ᵐ[μ]
      fun x => (CalderonN.chartVolume g x * f x) *
        parameterSecondOrder a b c (fun s => G (x,s)) z := by
    filter_upwards [CalderonN.ae_mem_of_measure_compl hμ] with x hx
    have hs : ContDiffOn ℝ ∞ (fun s => G (x,s)) V :=
      hJoint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs ↦ ⟨hKU hx,hs⟩)
    exact CalderonPatch.parameterSecondOrder_const_mul a b c
      (CalderonN.chartVolume g x * f x) hV hs hzV
  let H : Y → ℝ := fun x => (CalderonN.chartVolume g x * f x) *
    parameterSecondOrder a b c (fun s => G (x,s)) z
  have hKO : (K : Set Y) ⊆ Ω \ {z} := fun x hx ↦
    ⟨hKΩ hx,fun he ↦ hzK ((mem_singleton_iff.mp he) ▸ hx)⟩
  have hHarm := offDiagonal_harmonic_parameterSecondOrder_off_pole hΩ hg hG z hz a b c
  have hCont : ContinuousOn H (K : Set Y) :=
    (((CalderonN.contDiffOn_metric_volume hg).continuousOn.mono hKΩ).mul
      f.contDiff.continuous.continuousOn).mul (hHarm.1.continuousOn.mono hKO)
  have hIK : IntegrableOn H (K : Set Y) := hCont.integrableOn_compact K.isCompact
  have hzero (x : Y) (hx : x ∉ (K : Set Y)) : H x = 0 := by
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (f.tsupport_subset ht))
    change (CalderonN.chartVolume g x * f x) *
      parameterSecondOrder a b c (fun s => G (x,s)) z = 0
    rw [hf0,mul_zero,zero_mul]
  have hI : Integrable H := by
    have hi := (integrable_indicator_iff K.isCompact.isClosed.measurableSet).mpr hIK
    exact hi.congr (Eventually.of_forall fun x => by
      by_cases hx : x ∈ (K : Set Y)
      · exact indicator_of_mem hx H
      · rw [indicator_of_notMem hx,hzero x hx])
  have hFull : (∫ x, H x ∂μ) = ∫ x, H x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  refine ⟨V,hV,hzV,inter_subset_left,hInt,hI,?_⟩
  exact hJet.trans ((integral_congr_ae hFactor).trans hFull)

 theorem offDiagonal_jetFunctional_integral_off_pole
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (hzK : z ∉ (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ)) (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
    ∃ V : Set Y, ∃ hV : IsOpen V, ∃ hzV : z ∈ V, V ⊆ Ω ∧
      ∃ hP : ContDiffOn ℝ ∞ P V,
        Integrable (fun x => (CalderonN.chartVolume g x * f x) *
          offDiagonalParameterJet hΩ hg hG z hz D x) ∧
        D (CalderonPatch.smoothSecondJet hV hzV P hP) =
          ∫ x, (CalderonN.chartVolume g x * f x) *
            offDiagonalParameterJet hΩ hg hG z hz D x := by
  classical
  let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
  obtain ⟨a,b,c,hD⟩ := CalderonPatch.exists_parameterSecondOrder_for_jetFunctional D
  obtain ⟨V,hV,hzV,hVΩ,hP,hI,hEq⟩ :=
    offDiagonal_parameterSecondOrder_integral_off_pole hΩ hg hG K hKΩ z hz hzK f a b c
  have hFn : (fun x => (CalderonN.chartVolume g x * f x) *
      parameterSecondOrder a b c (fun s => G (x,s)) z) =ᵐ[volume]
        fun x => (CalderonN.chartVolume g x * f x) *
          offDiagonalParameterJet hΩ hg hG z hz D x := by
    filter_upwards with x
    by_cases hxK : x ∈ (K : Set Y)
    · have hx : x ∈ Ω \ {z} :=
        ⟨hKΩ hxK,fun he ↦ hzK ((mem_singleton_iff.mp he) ▸ hxK)⟩
      have hw : offDiagonalParameterJet hΩ hg hG z hz D x =
          parameterSecondOrder a b c (fun s => G (x,s)) z := by
        dsimp only [offDiagonalParameterJet]
        rw [dite_eq_left hx]
        exact hD (hΩ.sdiff isClosed_singleton)
          ⟨hz,fun he ↦ hx.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp he).symm)⟩
          (fun s => G (x,s)) (hG.harmonic_right hΩ hg hx.1).1
      rw [hw]
    · have hf0 : f x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht ↦ hxK (f.tsupport_subset ht))
      rw [hf0,mul_zero,zero_mul,zero_mul]
  refine ⟨V,hV,hzV,hVΩ,hP,hI.congr hFn,?_⟩
  exact (hD hV hzV P hP).trans (hEq.trans (integral_congr_ae hFn))

end WeightedCalderon.GreenSource
end
