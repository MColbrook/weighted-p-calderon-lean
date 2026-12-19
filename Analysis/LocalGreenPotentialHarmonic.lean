module

public import LocalGreenJetPairingSupport
public import Proof.CalderonN.DilationHarmonic

/-! Genuine local harmonicity of the actual metric-volume Green source potential
away from the actual source support. A true separated compact rectangle,
GreenGerm.harmonic_right and the pinned compact-parameter integral theorem
prove the PDE; no harmonic-potential or derivative-interchange premise is added.
Dimension two is retained.
Author: Codex AI. Reuses pinned BSD-3-Clause OpenAICalderon
FixedKernelIntegral and DilationHarmonic, with attribution to the actual local
Green kernel and metric-potential definitions used by the preceding modules. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open CalderonN (X MetricField SmoothMetric GreenGerm Harmonic)
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => X (m+1)
variable {Ω : Set (X (m+1))} (hΩ : IsOpen Ω) {g : MetricField (m+1)}
    (hg : SmoothMetric Ω g)
    {G : X (m+1) × X (m+1) → ℝ} (hG : GreenGerm Ω g G)

include hΩ hg hG in
theorem localGreen_compactPotential_harmonic_near_off_compact
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (hzK : z ∉ (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ)) :
    ∃ V : Set Y, ∃ hV : IsOpen V, z ∈ V ∧ V ⊆ Ω ∧
      Harmonic V g (compactKernelPotential K (metricVolumeTransposeKernel g G) f) := by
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
  have hPfun : (fun s => ∫ x, F x s ∂μ) = P := by
    funext s
    apply integral_congr_ae
    filter_upwards with x
    change (CalderonN.chartVolume g x * f x) * G (x,s) =
      (G (x,s) * CalderonN.chartVolume g x) * f x
    ring
  have hEq : ∀ x ∈ (K : Set Y), ∀ y ∈ V, CalderonN.laplace g (F x) y = 0 := by
    intro x hx y hy
    have hs := hG.harmonic_right hΩ hg (hKΩ hx)
    have hVx : V ⊆ Ω \ {x} := by
      intro s hsV
      refine ⟨hsV.1,?_⟩
      intro he
      have hxs := hUV (show (x,s) ∈ U ×ˢ V from ⟨hKU hx,hsV⟩)
      exact hxs.2.2 (mem_singleton_iff.mp he).symm
    change CalderonN.laplace g
      (fun s => (CalderonN.chartVolume g x * f x) * G (x,s)) y = 0
    rw [CalderonN.laplace_const_mul hV (hs.1.mono hVx) hy,hs.2 y (hVx hy),mul_zero]
  have hHarm := CalderonN.harmonic_integral_on_compact
    K.isCompact hKU hU hV hμ hF hEq
  rw [hPfun] at hHarm
  exact ⟨V,hV,hzV,inter_subset_left,hHarm⟩

include hΩ hg hG in
theorem localGreen_compactPotential_laplace_zero_off_compact
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (hzK : z ∉ (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ)) :
    CalderonN.laplace g
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) z = 0 := by
  obtain ⟨V,hV,hzV,hVΩ,hH⟩ :=
    localGreen_compactPotential_harmonic_near_off_compact hΩ hg hG K hKΩ z hz hzK f
  exact hH.2 z hzV

include hΩ hg hG in
theorem localGreen_compactPotential_laplace_zero_off_support
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (f : 𝓓_{K}(Y,ℝ))
    (hzf : z ∉ tsupport (f : Y → ℝ)) :
    CalderonN.laplace g
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) z = 0 := by
  let Kf : Compacts Y := ⟨tsupport (f : Y → ℝ),f.compact_supp⟩
  let ff : 𝓓_{Kf}(Y,ℝ) :=
    ⟨f,f.contDiff,fun x hx ↦ image_eq_zero_of_notMem_tsupport hx⟩
  have hKfΩ : (Kf : Set Y) ⊆ Ω := f.tsupport_subset.trans hKΩ
  have hP : compactKernelPotential Kf (metricVolumeTransposeKernel g G) ff =
      compactKernelPotential K (metricVolumeTransposeKernel g G) f := by
    funext y
    rw [compact_kernel_potential_eq_integral,compact_kernel_potential_eq_integral]
    rfl
  have h := localGreen_compactPotential_laplace_zero_off_compact
    hΩ hg hG Kf hKfΩ z hz hzf ff
  simpa only [hP] using h

end WeightedCalderon.GreenSource
end
