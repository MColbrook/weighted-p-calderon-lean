module

public import SmoothFlux
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual smooth globally Lipschitz flux agreeing on a genuine annulus

A true smooth regularization near zero and an actual compact cutoff above
the attained gradient band construct a globally smooth compactly supported
flux. It agrees with the literal p-flux and its actual Frechet derivative
on the full prescribed noncritical annulus. Its Lipschitz constant is
proved from compact support and smoothness. No global ellipticity or
convex extension is asserted or needed for the true native H1 chain rule.
Reuse: Mathlib compact-smooth Lipschitz theorem and the proved exact
flux regularization; new annular assembly by Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Filter Metric
open scoped InnerProductSpace ContDiff Topology NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_smooth_lipschitz_flux_agreeing_on_annulus
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ (J : E → E) (K : ℝ≥0),ContDiff ℝ (⊤ : ℕ∞) J ∧ HasCompactSupport J ∧
      LipschitzWith K J ∧
      (∀ a,c ≤ ‖a‖ → ‖a‖ ≤ B → J a=flux p 1 a) ∧
      ∀ a,c ≤ ‖a‖ → ‖a‖ ≤ B → fderiv ℝ J a=fluxDerivative p 1 a := by
  obtain ⟨J0,hJ0,hValue,hDerivative⟩ :=
    Approximation.exists_smooth_flux_regularization (E := E) p (c/2) (half_pos hc)
  have hKsub : closedBall (0 : E) (B+1) ⊆ ball 0 (B+2) := by
    intro a ha
    simp only [mem_closedBall,mem_ball,dist_zero_right] at *
    linarith
  obtain ⟨χ,V,hχ,hχc,_,hV,hKV,_,hχone,_⟩ := Extension.exists_cutoff_one_near_compact
    (closedBall (0 : E) (B+1)) (ball 0 (B+2)) (isCompact_closedBall _ _) isOpen_ball hKsub
  let J : E → E := fun a => χ a • J0 a
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J := hχ.smul hJ0
  have hJc : HasCompactSupport J := hχc.smul_right
  obtain ⟨K,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hJc hJ (by simp)
  have hPoint (a : E) (ha : ‖a‖ ≤ B) : a ∈ V :=
    hKV (by simpa only [mem_closedBall,dist_zero_right] using ha.trans (by linarith : B ≤ B+1))
  refine ⟨J,K,hJ,hJc,hLip,?_,?_⟩
  · intro a ha hBa
    change χ a • J0 a=flux p 1 a
    rw [hχone (hPoint a hBa),one_smul]
    exact hValue a (by linarith)
  · intro a ha hBa
    have heq : J =ᶠ[𝓝 a] J0 := by
      filter_upwards [hV.mem_nhds (hPoint a hBa)] with y hy
      change χ y • J0 y=J0 y
      rw [hχone hy,one_smul]
    rw [heq.fderiv_eq]
    exact hDerivative a (by linarith)


end WeightedCalderon.CriticalRegularity
