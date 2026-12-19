module

public import NoncriticalSmoothBootstrap

/-! Smoothness of the actual canonical gradient and actual Frechet
linearized tensor on a smooth noncritical region. This is a local statement
about the literal tensor, not a separately supplied smooth coefficient.
It is intended for the regular-region linear elliptic and geometric steps.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace Filter
open scoped InnerProductSpace Gradient ENNReal NNReal Topology

variable {n : ℕ}

theorem noncriticalState_contDiffOn_infty
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (noncriticalState u) Ω := by
  apply contDiffOn_pi.mpr
  intro l
  cases l with
  | inl i => exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffOn
  | inr l =>
    cases l with
    | inl j => exact hu
    | inr i =>
      intro x hx
      exact ((hu.contDiffAt (hΩ.mem_nhds hx)).partialDeriv i (by simp)).contDiffWithinAt

theorem gradient_contDiffOn_infty
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (∇ u) Ω := by
  have h := (stateGradient (n := n)).contDiff.comp_contDiffOn (noncriticalState_contDiffOn_infty Ω hΩ u hu)
  simpa only [Function.comp_def, stateGradient_noncriticalState] using h

theorem fluxDerivative_contDiffOn_of_noncritical
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (γ : E n → ℝ) (g : E n → E n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω)
    (hne : ∀ x ∈ Ω, g x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fluxDerivative p (γ x) (g x)) Ω := by
  intro x hx
  have hJ : ContDiffAt ℝ (⊤ : ℕ∞) (flux p 1) (g x) := contDiffAt_flux p 1 (g x) (hne x hx)
  have hDJ : ContDiffAt ℝ (⊤ : ℕ∞) (fun a : E n => fderiv ℝ (flux p 1) a) (g x) :=
    hJ.fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => γ y • fderiv ℝ (flux p 1) (g y)) x :=
    (hγ.contDiffAt (hΩ.mem_nhds hx)).smul (hDJ.comp x (hg.contDiffAt (hΩ.mem_nhds hx)))
  have heq : (fun y => γ y • fderiv ℝ (flux p 1) (g y)) =ᶠ[𝓝 x]
      (fun y => fluxDerivative p (γ y) (g y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    apply ContinuousLinearMap.ext
    intro b
    rw [fderiv_flux p 1 (g y) (hne y hy)]
    exact (fluxDerivative_weight p (γ y) (g y) b).symm
  exact (hc.congr_of_eventuallyEq heq.symm).contDiffWithinAt

theorem linearizedTensor_contDiffOn_of_smooth_noncritical
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (γ u : E n → ℝ)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (hne : ∀ x ∈ Ω, ∇ u x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fluxDerivative p (γ x) (∇ u x)) Ω :=
  fluxDerivative_contDiffOn_of_noncritical Ω hΩ p γ (∇ u) hγ (gradient_contDiffOn_infty Ω hΩ u hu) hne

end WeightedCalderon.NonlinearRegularity

end
