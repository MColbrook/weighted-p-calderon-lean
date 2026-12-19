module

public import CompactKernelJetComposition

/-! Actual source values and derivative jets agree at a closure contact of an
open region of source agreement. Smoothness is required only on the displayed
open regular region; no global continuity or derivative-equality certificate
is assumed. This supplies simultaneous coordinate invertibility from genuine
source agreement and ONE actually constructed source chart.
Reuses Mathlib Hausdorff limit uniqueness, genuine derivative germ locality
and the actual second-jet/Frechet derivative equivalence.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem eq_at_closure_of_continuousAt_eqOn
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {W : Set Y} {P : Y} (hP : P ∈ closure W)
    {f k : Y → E} (hf : ContinuousAt f P) (hk : ContinuousAt k P)
    (hEq : EqOn f k W) : f P = k P := by
  letI : NeBot (𝓝[W] P) := mem_closure_iff_nhdsWithin_neBot.mp hP
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.mono_left nhdsWithin_le_nhds) (hk.mono_left nhdsWithin_le_nhds)
    (hEq.eventuallyEq_of_mem self_mem_nhdsWithin)

theorem eqOn_fderiv_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set Y} (hW : IsOpen W) {f k : Y → E}
    (hEq : EqOn f k W) : EqOn (fderiv ℝ f) (fderiv ℝ k) W :=
  fun x hx => by
    have h : f =ᶠ[𝓝 x] k :=
      Filter.mem_of_superset (hW.mem_nhds hx) (fun y hy => hEq hy)
    exact h.fderiv_eq

theorem fderiv_eq_at_closure_of_smooth_eqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω W : Set Y} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {f k : Y → E} (hf : ContDiffOn ℝ ∞ f Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    {P : Y} (hPΩ : P ∈ Ω) (hPW : P ∈ closure W) (hEq : EqOn f k W) :
    fderiv ℝ f P = fderiv ℝ k P :=
  eq_at_closure_of_continuousAt_eqOn hPW
    ((hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).continuousOn.continuousAt
      (hΩ.mem_nhds hPΩ))
    ((hk.fderiv_of_isOpen hΩ (m := ∞) (by simp)).continuousOn.continuousAt
      (hΩ.mem_nhds hPΩ))
    (eqOn_fderiv_of_isOpen hW hEq)

theorem smoothSecondJet_eq_at_closure_of_smooth_eqOn
    {Ω W : Set Y} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {f k : Y → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    {P : Y} (hPΩ : P ∈ Ω) (hPW : P ∈ closure W) (hEq : EqOn f k W) :
    CalderonPatch.smoothSecondJet hΩ hPΩ f hf =
      CalderonPatch.smoothSecondJet hΩ hPΩ k hk := by
  apply (smoothSecondJet_eq_iff_fderivs hΩ hΩ hPΩ hPΩ hf hk).mpr
  refine ⟨eq_at_closure_of_continuousAt_eqOn hPW
    (hf.continuousOn.continuousAt (hΩ.mem_nhds hPΩ))
    (hk.continuousOn.continuousAt (hΩ.mem_nhds hPΩ)) hEq,
    fderiv_eq_at_closure_of_smooth_eqOn hΩ hW hf hk hPΩ hPW hEq,?_⟩
  exact fderiv_eq_at_closure_of_smooth_eqOn hΩ hW
    (hf.fderiv_of_isOpen hΩ (m := ∞) (by simp))
    (hk.fderiv_of_isOpen hΩ (m := ∞) (by simp))
    hPΩ hPW (eqOn_fderiv_of_isOpen hW hEq)

theorem isInvertible_fderiv_of_smooth_eqOn_closure
    {Ω W : Set Y} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {F₁ F₂ : Y → Y} (hF₁ : ContDiffOn ℝ ∞ F₁ Ω) (hF₂ : ContDiffOn ℝ ∞ F₂ Ω)
    {P : Y} (hPΩ : P ∈ Ω) (hPW : P ∈ closure W) (hEq : EqOn F₁ F₂ W)
    (hInv : (fderiv ℝ F₁ P).IsInvertible) :
    (fderiv ℝ F₂ P).IsInvertible := by
  rw [← fderiv_eq_at_closure_of_smooth_eqOn hΩ hW hF₁ hF₂ hPΩ hPW hEq]
  exact hInv

end WeightedCalderon.GreenSource
end
