module

public import PairedHessianGreenCharts
public import Proof.CalderonPatch.FrontierLocalExtension

/-! Actual touching-ball metric extension from regional physical source/Green
agreement. Both genuine harmonic charts, both full Green germs and the finite
paired Hessian family are CONSTRUCTED by the preceding actual kernel theorems.
The touching ball and a new contact are then constructed, and the checked local
metric extension is applied. The inverse values and first derivatives agree at
that contact, whose actual physical point lies in closure W minus W.
Physical DN initialization and nonlinear gauge/global continuation are separate.
Reuse: pinned BSD-3-Clause OpenAICalderon TouchingBall/FrontierLocalExtension;
actual source/Green/Hessian and closure-contact proofs. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_metric_extension_from_regional_source_agreement
    (hn : 3 ≤ m+1) {Ω W : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hW : IsOpen W)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric Ω g₁) (hg₂ : CalderonN.SmoothMetric Ω g₂)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω g₁ G₁) (hG₂ : CalderonN.GreenGerm Ω g₂ G₂)
    (P : Y) (hP : P ∈ Ω) (hPW : P ∈ closure W)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f) Ω)
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f) Ω)
    (hEq : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) W)
    (hMetricEq : EqOn g₁ g₂ W)
    (hGreenEq : EqOn G₁ G₂ (CalderonN.OffDiagonal W))
    (hPoutside : P ∉ W) :
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e₁ e₂ : OpenPartialHomeomorph Y Y)
      (B : Set Y) (q : Y) (ρ : ℝ),
      P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ Ω \ (Kcap : Set Y) ∧ e₂.source ⊆ Ω \ (Kcap : Set Y) ∧
      e₁.target = e₂.target ∧
      (∀ x ∈ e₁.source, ∀ i, e₁ x i = compactKernelPotential Kcap G₁ (f i) x) ∧
      (∀ x ∈ e₂.source, ∀ i, e₂ x i = compactKernelPotential Kcap G₂ (f i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      IsOpen B ∧ B ⊆ e₁.target ∧ q ∈ B ∧
      q ∈ closure ((e₁ '' (W ∩ (e₁.source ∩ e₂.source))) ∩ B) ∧
      q ∉ ((e₁ '' (W ∩ (e₁.source ∩ e₂.source))) ∩ B) ∧
      e₁.symm q = e₂.symm q ∧ fderiv ℝ e₁.symm q = fderiv ℝ e₂.symm q ∧
      e₁.symm q ∈ closure W ∧ e₁.symm q ∉ W ∧
      0 < ρ ∧ ball q ρ ⊆ B ∧
      EqOn (CalderonN.pullbackMetric g₁ e₁.symm)
        (CalderonN.pullbackMetric g₂ e₂.symm) (ball q ρ) := by
  obtain ⟨f,e₁,e₂,k,a,B,hData,hLI,hB,hz,hBt,hSpan,hzClosure⟩ :=
    exists_paired_compact_kernel_hessian_green_charts_of_regional_agreement
      (by omega : 2 ≤ m+1) hΩ hConn hW hg₁ hg₂ hG₁ hG₂ P hP hPW Kcap Kobs
      hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth₁ hSmooth₂ hEq hMetricEq hGreenEq
  rcases hData with ⟨hP₁,hP₂,hΩ₁,hΩ₂,ht,hc,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hMetric₁,hMetric₂,hHC₁,hHC₂,hGreen₁,hGreen₂,hSource,hOverlap⟩
  let T := (e₁ '' (W ∩ (e₁.source ∩ e₂.source))) ∩ B
  have hT : IsOpen T := hOverlap.1.inter hB
  have hzNot : e₁ P ∉ T := by
    rintro ⟨⟨x,hx,hxP⟩,_⟩
    exact hPoutside ((e₁.injOn hx.2.1 hP₁ hxP) ▸ hx.1)
  obtain ⟨c,r,q,hcT,hr,hqB,hqNot,hdist,hclosed,hball⟩ :=
    CalderonPatch.exists_touchingBall hB hT hz hzClosure hzNot
  have hqClosure : q ∈ closure T := by
    apply closure_mono hball
    rw [closure_ball c hr.ne']
    exact hdist.le
  let γ₁ := CalderonN.pullbackMetric g₁ e₁.symm
  let γ₂ := CalderonN.pullbackMetric g₂ e₂.symm
  have hm₁ : CalderonN.SmoothMetric B γ₁ :=
    ⟨fun i j => (hMetric₁.1 i j).mono hBt,fun x hx => hMetric₁.2 x (hBt hx)⟩
  have hm₂ : CalderonN.SmoothMetric B γ₂ :=
    ⟨fun i j => (hMetric₂.1 i j).mono hBt,fun x hx => hMetric₂.2 x (hBt hx)⟩
  have hc₁ : CalderonN.HarmonicCoordinates B γ₁ := fun i =>
    ⟨(hHC₁ i).1.mono hBt,fun x hx => (hHC₁ i).2 x (hBt hx)⟩
  have hc₂ : CalderonN.HarmonicCoordinates B γ₂ := fun i =>
    ⟨(hHC₂ i).1.mono hBt,fun x hx => (hHC₂ i).2 x (hBt hx)⟩
  have hg₁B := greenGerm_restrict_open hB hBt hGreen₁
  have hg₂B := greenGerm_restrict_open hB hBt hGreen₂
  let u₁ := fun i : Fin k => compactKernelPotential Kcap G₁ (a i) ∘ e₁.symm
  let u₂ := fun i : Fin k => compactKernelPotential Kcap G₂ (a i) ∘ e₂.symm
  have hu₁ : ∀ i, CalderonN.Harmonic B γ₁ (u₁ i) := fun i =>
    ⟨((hSource (a i)).1).1.mono hBt,fun x hx => ((hSource (a i)).1).2 x (hBt hx)⟩
  have hu₂ : ∀ i, CalderonN.Harmonic B γ₂ (u₂ i) := fun i =>
    ⟨((hSource (a i)).2.1).1.mono hBt,fun x hx => ((hSource (a i)).2.1).2 x (hBt hx)⟩
  have hpairs : ∀ i, EqOn (u₁ i) (u₂ i) T :=
    fun i => ((hSource (a i)).2.2).mono inter_subset_left
  have hmetric : EqOn γ₁ γ₂ T := hOverlap.2.2.2.2.1.mono inter_subset_left
  have hgreen : EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
      (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (CalderonN.OffDiagonal T) :=
    fun p hp => hOverlap.2.2.2.2.2 ⟨hp.1.1,hp.2.1.1,hp.2.2⟩
  obtain ⟨ρ,hρ,hρB,hExt⟩ :=
    CalderonPatch.localMetricExtension_at_touchingBall hn hB hT inter_subset_right
      hqB hr hdist hball hm₁ hm₂ hc₁ hc₂ hg₁B hg₂B hmetric hgreen hu₁ hu₂ hpairs (hSpan q hqB)
  have hi : EqOn e₁.symm e₂.symm T := hOverlap.2.2.2.1.mono inter_subset_left
  have hs₁ : ContDiffOn ℝ ∞ e₁.symm B := hes₁.mono hBt
  have hs₂ : ContDiffOn ℝ ∞ e₂.symm B := hes₂.mono (fun x hx => ht ▸ hBt hx)
  have hAt₁ := hs₁.continuousOn.continuousAt (hB.mem_nhds hqB)
  have hAt₂ := hs₂.continuousOn.continuousAt (hB.mem_nhds hqB)
  have hInv := eq_at_closure_of_continuousAt_eqOn hqClosure hAt₁ hAt₂ hi
  have hDInv := fderiv_eq_at_closure_of_smooth_eqOn hB hT hs₁ hs₂ hqB hqClosure hi
  have hMaps : MapsTo e₁.symm T W := by
    rintro y ⟨⟨x,hx,rfl⟩,_⟩
    rw [e₁.left_inv hx.2.1]
    exact hx.1
  have hPhysicalClosure : e₁.symm q ∈ closure W :=
    closure_mono (image_subset_iff.mpr hMaps) (mem_closure_image hAt₁ hqClosure)
  have hPhysicalNot : e₁.symm q ∉ W := by
    intro hxW
    apply hqNot
    refine ⟨⟨e₁.symm q,⟨hxW,e₁.map_target (hBt hqB),?_⟩,
      e₁.right_inv (hBt hqB)⟩,hqB⟩
    rw [hInv]
    exact e₂.map_target (ht ▸ hBt hqB)
  exact ⟨f,e₁,e₂,B,q,ρ,hP₁,hP₂,hΩ₁,hΩ₂,ht,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hB,hBt,hqB,hqClosure,hqNot,hInv,hDInv,hPhysicalClosure,hPhysicalNot,hρ,hρB,hExt⟩

end WeightedCalderon.GreenSource
end
