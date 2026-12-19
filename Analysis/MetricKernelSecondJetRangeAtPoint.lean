module

public import MetricKernelSecondJetRange
public import LocalGreenPotentialTranslation
public import LocalGreenJetTranslation

/-! Full ACTUAL compact cap-source jet range at an arbitrary point.
The true source/support/potential translation and unit-Jacobian Green transport
reduce to the proved coordinate-zero theorem. A genuine original-source jet
CLM is constructed independently by the proved compact-kernel continuity
theorem. The actual mutually inverse source pullbacks identify its range
with the translated range; no assumed continuity of an abstract source
equivalence or jet-range/translation certificate is needed.

Attribution: pinned BSD-3-Clause OpenAICalderon ChartTranslation and
PointwiseSmoothFamilyJets, actual source/potential/jet translation by the
separate Palomar AI agent. New full-range assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_metric_cap_full_secondJet_range_at_point
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (P : Y) (hP : P ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    ∃ J : 𝓓_{Kcap}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet hΩ hP
        (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f)
        (hSmooth Kcap hKcapΩ f)) ∧
      J.toLinearMap.range = (CalderonPatch.laplaceOnSecondJet g P).ker := by
  let T : Set Y := (P+·) ⁻¹' Ω
  have hT : IsOpen T := hΩ.preimage (continuous_const.add continuous_id)
  have h0T : (0 : Y) ∈ T := by
    change P+0 ∈ Ω
    simpa only [add_zero] using hP
  have hImage : (Homeomorph.addLeft P).symm '' Ω = T := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (Homeomorph.addLeft P) ((Homeomorph.addLeft P).symm y) ∈ Ω
      rwa [Homeomorph.apply_symm_apply]
    · intro hx
      exact ⟨P+x,hx,(Homeomorph.addLeft P).symm_apply_apply x⟩
  have hConnT : IsConnected T :=
    hImage ▸ hConn.image (Homeomorph.addLeft P).symm
      (Homeomorph.addLeft P).symm.continuous.continuousOn
  let gt : CalderonN.MetricField (m+1) := fun y => g (P+y)
  let Gt : Y × Y → ℝ := fun z => G (P+z.1,P+z.2)
  have hgt : CalderonN.SmoothMetric T gt := CalderonPatch.smoothMetric_translate hg P
  have hGt : CalderonN.GreenGerm T gt Gt := CalderonPatch.greenGerm_translate hΩ hG P
  let Kct := translatedSourceCompact P Kcap
  let Kot := translatedSourceCompact P Kobs
  have hKct : (Kct : Set Y) ⊆ T := translatedSourceCompact_subset P Kcap hKcapΩ
  have hKot : (Kot : Set Y) ⊆ T := translatedSourceCompact_subset P Kobs hKobsΩ
  have hKot0 : (Kot : Set Y) ∈ 𝓝 0 := by
    have he : (Kot : Set Y) = (P+·) ⁻¹' (Kobs : Set Y) :=
      Set.ext (mem_translatedSourceCompact P Kobs)
    rw [he]
    exact (show Continuous (fun x : Y => P+x) from
        continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa only [add_zero] using hKobsP)
  have h0Kct : (0 : Y) ∉ (Kct : Set Y) := by
    intro hx
    have h := (mem_translatedSourceCompact P Kcap 0).mp hx
    exact hPKcap (by simpa only [add_zero] using h)
  let Vt : Set Y := (P+·) ⁻¹' V
  have hVt : IsOpen Vt := hV.preimage (continuous_const.add continuous_id)
  have hVtne : Vt.Nonempty := by
    obtain ⟨v,hv⟩ := hVne
    refine ⟨-P+v,?_⟩
    change P+(-P+v) ∈ V
    simpa only [add_neg_cancel_left] using hv
  have hVtKct : Vt ⊆ (Kct : Set Y) :=
    fun x hx => (mem_translatedSourceCompact P Kcap x).mpr (hVKcap hx)
  have hSt := metricCompactPotentials_smooth_translate P g G hSmooth
  obtain ⟨Jt,hJt,hRt⟩ := exists_metric_cap_full_secondJet_range
    hn hT hConnT hgt hGt h0T Kct Kot hKct hKot hKot0 h0Kct hVt hVtne hVtKct
    (hSt Kct hKct) (hSt Kot hKot)
  obtain ⟨J,hJ⟩ := exists_compact_kernel_second_jet_evaluation
    Kcap (metricVolumeTransposeKernel g G) hΩ
    (fun x hx => metric_compact_kernel_integrable hg hG Kcap hKcapΩ x hx)
    (hSmooth Kcap hKcapΩ) hP
  have hComp (f : 𝓓_{Kcap}(Y,ℝ)) :
      Jt (translateSourceTest P Kcap f) = J f := by
    rw [hJt,hJ]
    have htrans := metricCompactPotential_secondJet_translate
      P 0 Kcap g G f hΩ (by simpa only [add_zero] using hP)
        (hSmooth Kcap hKcapΩ f)
    simpa only [add_zero] using htrans
  refine ⟨J,hJ,?_⟩
  have hRanges : J.toLinearMap.range = Jt.toLinearMap.range := by
    ext v
    constructor
    · rintro ⟨f,hf⟩
      refine ⟨translateSourceTest P Kcap f,?_⟩
      change Jt (translateSourceTest P Kcap f) = v
      rw [hComp]
      exact hf
    · rintro ⟨f,hf⟩
      refine ⟨untranslateSourceTest P Kcap f,?_⟩
      change J (untranslateSourceTest P Kcap f) = v
      rw [← hComp,translate_untranslateSourceTest]
      exact hf
  rw [hRanges,hRt]
  change (CalderonPatch.laplaceOnSecondJet (fun y => g (P+y)) 0).ker =
    (CalderonPatch.laplaceOnSecondJet g P).ker
  rw [laplaceOnSecondJet_translate,add_zero]

end WeightedCalderon.GreenSource
end
