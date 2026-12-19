module

public import GradientWindowEquicontinuity
public import CompactGradientSubsequence

/-!
# Actual compact-window gradient functions and uniform subsequences

The bounded continuous functions are genuinely constructed by restriction
to the compact inner closed ball. Actual window estimates prove their
metric equicontinuity and the genuine point bounds put their ranges in a
compact Euclidean ball. Mathlib Arzela-Ascoli then constructs a strictly
increasing uniformly convergent subsequence. The later capped-source
wrapper must derive the window and point bounds from its actual weak PDE.
Author: Codex AI; reuse pinned Mathlib compactness.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def compactGradientWindowFunction {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hG : Continuous G) :
    closedBall z (R/512) →ᵇ EuclideanSpace ℝ (Fin n) :=
  letI : CompactSpace (closedBall z (R/512)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  BoundedContinuousFunction.mkOfCompact ⟨fun x => G x,hG.comp continuous_subtype_val⟩

@[simp] theorem compactGradientWindowFunction_apply {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hG : Continuous G)
    (x : closedBall z (R/512)) : compactGradientWindowFunction z R G hG x=G x := rfl

theorem exists_uniform_gradient_window_subsequence {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n))
    {R R0 : ℝ} (hR : 0 < R) (hR0 : 0 < R0) (hBallK : closedBall z R ⊆ K)
    (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : ∀ k,Continuous (G k))
    (J : (δ : ℝ) → 0 < δ → ℕ)
    (hModulus : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) (r : ℝ),0 < r → r ≤ R0 →
      closedBall w r ⊆ K → ball w r ⊆ ball z (R/256) → ∀ (δ : ℝ) (hδ : 0 < δ),
      ∀ x ∈ ball w (quarterRadius r (J δ hδ)),∀ y ∈ ball w (quarterRadius r (J δ hδ)),
        ‖G k x-G k y‖ ≤ δ)
    {B : ℝ} (hBound : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),x ∈ closedBall z (R/512) → ‖G k x‖ ≤ B) :
    ∃ (H : closedBall z (R/512) →ᵇ EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto ((fun k => compactGradientWindowFunction z R (G k) (hG k)) ∘ φ) atTop (𝓝 H) := by
  letI : CompactSpace (closedBall z (R/512)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (k : ℕ) := compactGradientWindowFunction z R (G k) (hG k)
  have hEqui : Equicontinuous (fun (k : ℕ) (x : closedBall z (R/512)) => F k x) :=
    gradient_windows_equicontinuous_on_inner_closedBall K z hR hR0 hBallK G J hModulus
  have hFBound (k : ℕ) (x : closedBall z (R/512)) : ‖F k x‖ ≤ B := hBound k x x.property
  exact exists_uniform_gradient_subsequence_on_compact F hEqui hFBound


end WeightedCalderon.CriticalRegularity
