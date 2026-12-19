module

public import OrdinaryKernelSecondJetRangeAtPoint
public import Proof.CalderonPatch.SourceJetRange
public import Mathlib.LinearAlgebra.Pi

/-! The ACTUAL ordinary compact-kernel potentials form a linear smooth
source family on the displayed open region. The outside-region values
are set to zero solely to provide a global function-valued linear map.
All values, derivatives and jets asserted on the observation region
are the original kernel potentials. Genuine point evaluation CLMs give
linearity, not a supplied linear-solution-family certificate.

Full actual cap jet range then realizes every genuine continuous covector
by a real compact source. Reuses pinned BSD-3-Clause OpenAICalderon
SourceJetRange and the separately proved actual compact-kernel bounds.
New interfaces/assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def compactKernelSourceLinear
    (K : Compacts Y) (G : Y × Y → ℝ) {U : Set Y}
    (hRows : ∀ x ∈ U, IntegrableOn (fun y => G (x,y)) (K : Set Y)) :
    𝓓_{K}(Y,ℝ) →ₗ[ℝ] (Y → ℝ) := by
  classical
  exact LinearMap.pi (fun x => if hx : x ∈ U then
    (Classical.choose (exists_compact_kernel_evaluation K G x (hRows x hx))).toLinearMap
    else 0)

theorem compactKernelSourceLinear_apply
    (K : Compacts Y) (G : Y × Y → ℝ) {U : Set Y}
    (hRows : ∀ x ∈ U, IntegrableOn (fun y => G (x,y)) (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ)) (x : Y) (hx : x ∈ U) :
    compactKernelSourceLinear K G hRows f x = compactKernelPotential K G f x := by
  classical
  change (if hy : x ∈ U then
    (Classical.choose (exists_compact_kernel_evaluation K G x (hRows x hy))).toLinearMap
    else 0) f = _
  rw [dite_eq_left hx]
  exact Classical.choose_spec (exists_compact_kernel_evaluation K G x (hRows x hx)) f

theorem compactKernelSourceLinear_smooth
    (K : Compacts Y) (G : Y × Y → ℝ) {U : Set Y}
    (hRows : ∀ x ∈ U, IntegrableOn (fun y => G (x,y)) (K : Set Y))
    (hSmooth : ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) U)
    (f : 𝓓_{K}(Y,ℝ)) :
    ContDiffOn ℝ ∞ (compactKernelSourceLinear K G hRows f) U :=
  (hSmooth f).congr (fun x hx => compactKernelSourceLinear_apply K G hRows f x hx)

theorem compactKernelSourceLinear_secondJet
    (K : Compacts Y) (G : Y × Y → ℝ) {U : Set Y} (hU : IsOpen U)
    (hRows : ∀ x ∈ U, IntegrableOn (fun y => G (x,y)) (K : Set Y))
    (hSmooth : ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) U)
    (P : Y) (hP : P ∈ U) (f : 𝓓_{K}(Y,ℝ)) :
    CalderonPatch.sourceSecondJet hU hP (compactKernelSourceLinear K G hRows)
      (compactKernelSourceLinear_smooth K G hRows hSmooth) f =
      CalderonPatch.smoothSecondJet hU hP (compactKernelPotential K G f) (hSmooth f) := by
  rw [CalderonPatch.sourceSecondJet_apply]
  apply CalderonPatch.smoothSecondJet_congr_germ hU hU hP hP
  exact Filter.mem_of_superset (hU.mem_nhds hP)
    (fun x hx => compactKernelSourceLinear_apply K G hRows f x hx)

theorem exists_compact_kernel_source_fderiv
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
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G f) Ω)
    (D : Y →L[ℝ] ℝ) :
    ∃ f : 𝓓_{Kcap}(Y,ℝ), fderiv ℝ (compactKernelPotential Kcap G f) P = D := by
  obtain ⟨J,hJ,hRange⟩ := exists_ordinary_cap_full_secondJet_range_at_point
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap hV hVne hVKcap hSmooth
  let rows := fun x hx => greenGerm_row_integrable_on_compact hG Kcap hKcapΩ x hx
  let u := compactKernelSourceLinear Kcap G rows
  have hu : ∀ f : 𝓓_{Kcap}(Y,ℝ), ContDiffOn ℝ ∞ (u f) Ω :=
    compactKernelSourceLinear_smooth Kcap G rows (hSmooth Kcap hKcapΩ)
  have hEq : CalderonPatch.sourceSecondJet hΩ hP u hu = J.toLinearMap := by
    apply LinearMap.ext
    intro f
    rw [compactKernelSourceLinear_secondJet]
    exact (hJ f).symm
  have hr : (CalderonPatch.sourceSecondJet hΩ hP u hu).range =
      (CalderonPatch.laplaceOnSecondJet g P).ker := by
    rw [hEq]
    exact hRange
  obtain ⟨f,hf⟩ := CalderonPatch.exists_source_fderiv_of_harmonicJetRange
    hΩ hP (hg.2 P hP) u hu hr D
  have hNear : u f =ᶠ[𝓝 P] compactKernelPotential Kcap G f :=
    Filter.mem_of_superset (hΩ.mem_nhds hP)
      (fun x hx => compactKernelSourceLinear_apply Kcap G rows f x hx)
  exact ⟨f,hNear.fderiv_eq.symm.trans hf⟩

end WeightedCalderon.GreenSource
end
