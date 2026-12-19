module

public import GreenGlobalMetricPotential
public import SmoothMetricExtension
public import Proof.CalderonN.LocalChartExtension

/-! Smooth compact-source potentials from a bare local GreenGerm.
At each point a genuine local SPD metric extension and compact source
cutoff reduce to the actual global-metric solve. The complementary
source vanishes on a whole neighborhood, so its integral is smooth
by proved off-diagonal integration. This derives the smoothness input
previously displayed in local jet lemmas; it is not a new field.
The source dimension is exactly n>=2, retaining dimension two.
Codex AI; reuses the separately checked metric
extension and pinned BSD-3-Clause OpenAICalderon / Apache-2.0 Mathlib. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory
open CalderonN
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem contDiffAt_bareGreenGerm_source_potential
    (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} (hg : SmoothMetric Ω g)
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) {P : X n} (hP : P ∈ Ω) :
    ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * f y) P := by
  obtain ⟨V,gg,hV,hPV,hVΩ,hgg,hggEq⟩ :=
    ConductivityMetric.exists_global_smoothMetric_of_local Ω hΩ g hg P hP
  obtain ⟨χ,W,hχ,hχc,hχV,hW,hPW,hWV,hχone,_⟩ :=
    Extension.exists_cutoff_one_near_compact ({P} : Set (X n)) V
      isCompact_singleton hV (singleton_subset_iff.mpr hPV)
  let near : X n → ℝ := fun x => χ x * f x
  let far : X n → ℝ := fun x => f x - χ x * f x
  have hnearSmooth : ContDiff ℝ ∞ near := hχ.mul hf
  have hnc : HasCompactSupport near := hχc.mul_right
  have hnV : tsupport near ⊆ V := tsupport_mul_subset_left.trans hχV
  have hGv : GreenGerm V gg G :=
    hG.restrict_congr_metric hΩ hV hVΩ hg hggEq.symm
  have hnear : ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * near y) P :=
    contDiffAt_greenGerm_globalMetric_potential hn hV hgg hGv
      near hnearSmooth hnc hnV hPV
  have hfar : ContDiff ℝ ∞ far := hf.sub (hχ.mul hf)
  have hfarc : HasCompactSupport far :=
    hfc.mono (fun x hx hz => hx (by simp only [far,hz,mul_zero,sub_self]))
  have hfarS : tsupport far ⊆ tsupport f := by
    apply closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    apply hx
    simp only [far,image_eq_zero_of_notMem_tsupport hn,mul_zero,sub_self]
  have hPlateau : P ∈ W := hPW (mem_singleton P)
  have hfarZero : far =ᶠ[nhds P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hW.mem_nhds hPlateau] with x hx
    simp only [far,hχone hx,one_mul,sub_self]
  have hnotfar : P ∉ tsupport far :=
    notMem_tsupport_iff_eventuallyEq.mpr hfarZero
  have hFarOn := contDiffOn_offDiagonal_source_integral hΩ G hG.1 far
    hfar hfarc (hfarS.trans hfs)
  have hFarAt : ContDiffAt ℝ ∞ (fun x => ∫ y, G (x,y) * far y) P :=
    (hFarOn P ⟨hP,hnotfar⟩).contDiffAt
      ((hΩ.sdiff (isClosed_tsupport far)).mem_nhds ⟨hP,hnotfar⟩)
  apply (hnear.add hFarAt).congr_of_eventuallyEq
  filter_upwards [hΩ.mem_nhds hP] with x hx
  have hnI := greenGerm_integrable_compact_source hΩ hG near
    hnearSmooth.continuous hnc (hnV.trans hVΩ) hx
  have hfI := greenGerm_integrable_compact_source hΩ hG far
    hfar.continuous hfarc (hfarS.trans hfs) hx
  rw [← integral_add hnI hfI]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [near,far]
  ring

theorem contDiffOn_bareGreenGerm_source_potential
    (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} (hg : SmoothMetric Ω g)
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, G (x,y) * f y) Ω :=
  fun _ hx => (contDiffAt_bareGreenGerm_source_potential
    hn hΩ hg hG f hf hfc hfs hx).contDiffWithinAt

end WeightedCalderon.GreenSource
end
