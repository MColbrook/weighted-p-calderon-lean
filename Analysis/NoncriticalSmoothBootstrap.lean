module

public import NoncriticalEllipticity

/-! Actual interior C-infinity bootstrap for a noncritical weighted
p-harmonic C2 function. The finite autonomous system (x,u,Du), its actual
weak equations, the smooth constitutive extension, and compact-range
ellipticity bounds are all constructed in the preceding modules.

The analytic regularity step reuses PDEAtlas Team's proved autonomous
bootstrap, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, rechecked in exact Lean 4.35.0.
This is not the separate global critical weak-solution C1alpha theorem.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace Metric
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped InnerProductSpace Gradient ENNReal NNReal

variable {n : ℕ} [Fact (0 < n)]

theorem contDiffOn_infty_of_noncritical_weighted_pLaplace
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (hp : 1 < p) (γ u : E n → ℝ)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγpos : ∀ x ∈ Ω, 0 < γ x)
    (hu : ContDiffOn ℝ 2 u Ω) (hne : ∀ x ∈ Ω, ∇ u x ≠ 0)
    (heq : HasZeroWeakDivergenceOn Ω (fun i x => flux p (γ x) (∇ u x) i)) :
    ContDiffOn ℝ (⊤ : ℕ∞) u Ω := by
  obtain ⟨q, hq2, hq⟩ := exists_bootstrap_exponent (Fact.out : 0 < n)
  intro x hx
  obtain ⟨r, hr, hKr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨ε, θ, Λ, hε, hθ, hΛ, hband, hbound, hell⟩ :=
    exists_regularizedState_compact_ellipticity Ω hΩ p hp γ u hγ hγpos hu hne
      (closedBall x r) (isCompact_closedBall x r) ⟨x, mem_closedBall_self hr.le⟩ hKr
  have hVΩ : ball x r ⊆ Ω := ball_subset_closedBall.trans hKr
  have huV : ContDiffOn ℝ 2 u (ball x r) := hu.mono hVΩ
  have hγV : ContDiffOn ℝ 1 γ (ball x r) := (hγ.of_le (by simp)).contDiffOn
  have hsys := hasZeroWeakDivergenceOn_regularizedState_system (ball x r) isOpen_ball p ε hε γ u
    hγV huV (fun y hy => hband y (ball_subset_closedBall hy)) (heq.mono hVΩ)
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (noncriticalState u) (ball x r) :=
    contDiffOn_infty_of_autonomous_system hq2 hq isOpen_ball
      (regularizedCoefficient_contDiff p ε hε γ hγ)
      (regularizedForcing_contDiff p ε hε γ hγ)
      (noncriticalState_contDiffOn_one (ball x r) isOpen_ball u huV) hθ hΛ
      (fun y hy => hbound y (ball_subset_closedBall hy))
      (fun y hy => hell y (ball_subset_closedBall hy)) hsys
  have huSmooth : ContDiffOn ℝ (⊤ : ℕ∞) u (ball x r) :=
    contDiffOn_pi.mp hsmooth (.inr (.inl ()))
  exact (huSmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt

end WeightedCalderon.NonlinearRegularity

end
