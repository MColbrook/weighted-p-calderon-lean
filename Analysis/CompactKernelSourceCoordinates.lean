module

public import CompactKernelSourceHarmonic
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Genuine finite source coordinates from the proved actual ordinary Green
jet range. A real compact source realizes each coordinate covector; the
resulting potential tuple has derivative the identity and hence is an actual
local smooth diffeomorphism. Its components are genuinely harmonic on its
source. No coordinate chart, invertibility or harmonic-coordinate certificate
is assumed. All regular metric/Green/source-smoothness hypotheses stay visible.
The inverse-function construction adapts the proof pattern of pinned
BSD-3-Clause OpenAICalderon SourceCoordinateChart to Euclidean open regions,
using Mathlib's kernel-checked smooth inverse function theorem.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_smooth_local_chart_of_invertible_fderiv
    {U : Set Y} (hU : IsOpen U) {P : Y} (hP : P ∈ U)
    {F : Y → Y} (hF : ContDiffOn ℝ ∞ F U)
    (hInv : (fderiv ℝ F P).IsInvertible) :
    ∃ e : OpenPartialHomeomorph Y Y,
      P ∈ e.source ∧ e.source ⊆ U ∧ EqOn e F e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  classical
  have hFP := hF.contDiffAt (hU.mem_nhds hP)
  obtain ⟨B,hB⟩ := hInv
  have hD : HasFDerivAt F (B : Y →L[ℝ] Y) P :=
    hB ▸ (hFP.differentiableAt (by simp)).hasFDerivAt
  let k := hFP.toOpenPartialHomeomorph F hD (by simp)
  have hPk : P ∈ k.source :=
    hFP.mem_toOpenPartialHomeomorph_source hD (by simp)
  let V := U ∩ (fderiv ℝ F) ⁻¹' {A | ContinuousLinearMap.IsInvertible A}
  have hV : IsOpen V :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
      hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let e := k.restr V
  have hesrc : e.source = k.source ∩ V := k.restr_source' V hV
  have heU : e.source ⊆ U := fun _ hx =>
    (show _ ∈ k.source ∩ V from hesrc ▸ hx).2.1
  refine ⟨e,hesrc.symm ▸ ⟨hPk,hP,⟨B,hB⟩⟩,heU,
    (fun _ _ => rfl),hF.mono heU,?_⟩
  intro y hy
  have hx := e.map_target hy
  have hxU := heU hx
  have hFx := hF.contDiffAt (hU.mem_nhds hxU)
  obtain ⟨A,hA⟩ := (show e.symm y ∈ k.source ∩ V from hesrc ▸ hx).2.2
  exact (e.contDiffAt_symm hy
    (hA ▸ (hFx.differentiableAt (by simp)).hasFDerivAt) hFx).contDiffWithinAt

theorem exists_compact_kernel_source_coordinates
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
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) Ω) :
    ∃ (f : Fin (m+1) → 𝓓_{Kcap}(Y,ℝ)) (e : OpenPartialHomeomorph Y Y),
      P ∈ e.source ∧ e.source ⊆ Ω \ (Kcap : Set Y) ∧
      (∀ x ∈ e.source, ∀ i, e x i = compactKernelPotential Kcap G (f i) x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ i, CalderonN.Harmonic e.source g (compactKernelPotential Kcap G (f i))) := by
  classical
  have hex (i : Fin (m+1)) :
      ∃ f : 𝓓_{Kcap}(Y,ℝ), fderiv ℝ (compactKernelPotential Kcap G f) P =
        PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i :=
    exists_compact_kernel_source_fderiv hn hΩ hConn hg hG P hP
      Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth _
  choose f hf using hex
  let F : Y → Y := fun x => WithLp.toLp 2
    (fun i => compactKernelPotential Kcap G (f i) x)
  have hF : ContDiffOn ℝ ∞ F Ω :=
    (contDiffOn_piLp 2).mpr (fun i => hSmooth Kcap hKcapΩ (f i))
  have hD : HasFDerivAt F (ContinuousLinearMap.id ℝ Y) P := by
    apply HasFDerivWithinAt.hasFDerivAt (s := Set.univ) ?_ Filter.univ_mem
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    have hi := ((hSmooth Kcap hKcapΩ (f i)).contDiffAt
      (hΩ.mem_nhds hP)).differentiableAt (by simp)
    simpa only [ContinuousLinearMap.comp_id] using
      (hf i ▸ hi.hasFDerivAt).hasFDerivWithinAt
  have hInv : (fderiv ℝ F P).IsInvertible := by
    rw [hD.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have hΩK : IsOpen (Ω \ (Kcap : Set Y)) :=
    hΩ.sdiff Kcap.isCompact.isClosed
  obtain ⟨e,hPe,heΩ,hEq,he,hes⟩ :=
    exists_smooth_local_chart_of_invertible_fderiv hΩK ⟨hP,hPKcap⟩
      (hF.mono sdiff_subset) hInv
  refine ⟨f,e,hPe,heΩ,?_,he,hes,?_⟩
  · intro x hx i
    exact congrArg (fun y : Y => y i) (hEq hx)
  · intro i
    have hi := ordinary_compactPotential_harmonic_off_compact
      hΩ hg hG Kcap hKcapΩ (f i) (hSmooth Kcap hKcapΩ (f i))
    exact ⟨hi.1.mono heΩ,fun x hx => hi.2 x (heΩ hx)⟩

end WeightedCalderon.GreenSource
end
