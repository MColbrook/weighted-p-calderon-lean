module

public import PairedSmoothCharts

/-! Actual paired source coordinates from the first background's proved full
ordinary-source jet range and genuine source agreement on an open physical set.
The SAME physical compact sources label both charts. Second-side invertibility,
both inverses, a common target and an open inverse-agreement image at the contact
are constructed. Physical DN-to-source agreement remains separate.
Author: Codex AI primary Codex AI. Reuse: actual Green jet range, Mathlib smooth
inverse theorem, and the checked closure-contact and common-target lemmas. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_paired_compact_kernel_source_coordinates_of_source_agreement
    (hn : 2 ≤ m+1) {Ω W : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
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
      EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) W) :
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e₁ e₂ : OpenPartialHomeomorph Y Y),
      P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ Ω \ (Kcap : Set Y) ∧ e₂.source ⊆ Ω \ (Kcap : Set Y) ∧
      e₁.target = e₂.target ∧ e₁ P = e₂ P ∧
      (∀ x ∈ e₁.source, ∀ i, e₁ x i = compactKernelPotential Kcap G₁ (f i) x) ∧
      (∀ x ∈ e₂.source, ∀ i, e₂ x i = compactKernelPotential Kcap G₂ (f i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      (∀ i, CalderonN.Harmonic e₁.source g₁ (compactKernelPotential Kcap G₁ (f i))) ∧
      (∀ i, CalderonN.Harmonic e₂.source g₂ (compactKernelPotential Kcap G₂ (f i))) ∧
      (let T := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen T ∧ T ⊆ e₁.target ∩ e₂.target ∧
         e₁ P ∈ closure T ∧ EqOn e₁.symm e₂.symm T) := by
  classical
  have hex (i : Fin (m+1)) :
      ∃ f : 𝓓_{Kcap}(Y,ℝ), fderiv ℝ (compactKernelPotential Kcap G₁ f) P =
        PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i :=
    exists_compact_kernel_source_fderiv hn hΩ hConn hg₁ hG₁ P hP
      Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth₁ _
  choose f hf using hex
  let F₁ : Y → Y := fun x => WithLp.toLp 2
    (fun i => compactKernelPotential Kcap G₁ (f i) x)
  let F₂ : Y → Y := fun x => WithLp.toLp 2
    (fun i => compactKernelPotential Kcap G₂ (f i) x)
  have hF₁ : ContDiffOn ℝ ∞ F₁ Ω :=
    (contDiffOn_piLp 2).mpr (fun i => hSmooth₁ Kcap hKcapΩ (f i))
  have hF₂ : ContDiffOn ℝ ∞ F₂ Ω :=
    (contDiffOn_piLp 2).mpr (fun i => hSmooth₂ Kcap hKcapΩ (f i))
  have hD : HasFDerivAt F₁ (ContinuousLinearMap.id ℝ Y) P := by
    apply HasFDerivWithinAt.hasFDerivAt (s := Set.univ) ?_ Filter.univ_mem
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    have hi := ((hSmooth₁ Kcap hKcapΩ (f i)).contDiffAt
      (hΩ.mem_nhds hP)).differentiableAt (by simp)
    simpa only [ContinuousLinearMap.comp_id] using
      (hf i ▸ hi.hasFDerivAt).hasFDerivWithinAt
  have hInv : (fderiv ℝ F₁ P).IsInvertible := by
    rw [hD.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have hFEq : EqOn F₁ F₂ W := by
    intro x hx
    ext i
    exact hEq (f i) hx
  have hΩK : IsOpen (Ω \ (Kcap : Set Y)) := hΩ.sdiff Kcap.isCompact.isClosed
  obtain ⟨e₁,e₂,hPe₁,hPe₂,he₁Ω,he₂Ω,ht,hc,hE₁,hE₂,he₁,hei₁,he₂,hei₂,hEEq⟩ :=
    exists_paired_smooth_charts_of_closure_agreement hΩK hW ⟨hP,hPKcap⟩ hPW
      (hF₁.mono sdiff_subset) (hF₂.mono sdiff_subset) hFEq hInv
  refine ⟨f,e₁,e₂,hPe₁,hPe₂,he₁Ω,he₂Ω,ht,hc,?_,?_,
    he₁,hei₁,he₂,hei₂,?_,?_,paired_chart_overlap_image e₁ e₂ hW hPW hPe₁ hPe₂ hEEq⟩
  · intro x hx i
    exact congrArg (fun y : Y => y i) (hE₁ hx)
  · intro x hx i
    exact congrArg (fun y : Y => y i) (hE₂ hx)
  · intro i
    have hh := ordinary_compactPotential_harmonic_off_compact
      hΩ hg₁ hG₁ Kcap hKcapΩ (f i) (hSmooth₁ Kcap hKcapΩ (f i))
    exact ⟨hh.1.mono he₁Ω,fun x hx => hh.2 x (he₁Ω hx)⟩
  · intro i
    have hh := ordinary_compactPotential_harmonic_off_compact
      hΩ hg₂ hG₂ Kcap hKcapΩ (f i) (hSmooth₂ Kcap hKcapΩ (f i))
    exact ⟨hh.1.mono he₂Ω,fun x hx => hh.2 x (he₂Ω hx)⟩

end WeightedCalderon.GreenSource
end
