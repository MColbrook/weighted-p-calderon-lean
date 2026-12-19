module

public import LinearizedMetricOperator
public import ClassicalNoncriticalEquation

/-!
# A genuine nonlinear background is harmonic in its constructed metric

The actual DJ background identity is proved also at zero. On any smooth
noncritical region, the literal compact-test weighted p-Laplace equation
therefore gives the literal linearized-tensor equation and actual metric
harmonicity. Smoothness and positivity are displayed; no metric harmonicity,
linearized PDE or gradient regularity conclusion is an assumed certificate.
Author: Codex AI. Reuses the actual derivative and
background algebra, classical weak-divergence/fundamental-lemma proofs,
Mathlib calculus and the attributed conductivity metric construction.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Gradient

set_option backward.isDefEq.respectTransparency false

theorem fluxDerivative_background_all {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p γ : ℝ) (a : E) : fluxDerivative p γ a a = (p - 1) • flux p γ a := by
  by_cases ha : a = 0
  · simp [ha, fluxDerivative_apply, linearizedAction, flux]
  · exact (fluxDerivative_apply p γ a a).trans (linearizedAction_background p γ a ha)

set_option maxHeartbeats 1500000 in
theorem background_harmonic_of_nonlinear_weak_equation {n : ℕ}
    (hn : 2 < n) (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (hp : 1 < p)
    (γ u : Space n → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ (Ω : Set (Space n))) (hu : ContDiffOn ℝ ∞ u (Ω : Set (Space n)))
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hne : ∀ x ∈ Ω, gradient u x ≠ 0)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, ⟪flux p (γ x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) :
    CalderonN.Harmonic (Ω : Set (Space n)) (linearizedMetric p γ (gradient u)) u := by
  let F : Space n → Space n := fun x ↦ fluxDerivative p (γ x) (gradient u x) (gradient u x)
  have hFlux := Nonlinear.weighted_flux_contDiffOn_of_smooth_noncritical
    (Ω : Set (Space n)) Ω.isOpen p γ u hγ hu hne
  have hF : ContDiffOn ℝ ∞ F (Ω : Set (Space n)) :=
    ((contDiffOn_const (c := p-1)).smul hFlux).congr
      (fun x hx ↦ fluxDerivative_background_all p (γ x) (gradient u x))
  have htest (φ : SmoothTest Ω) :
      (∫ x : Space n, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
    simp only [F, fluxDerivative_background_all, real_inner_smul_left]
    rw [integral_const_mul, heq φ, mul_zero]
  have hweak := Nonlinear.hasZeroWeakDivergenceOn_of_continuousOn_inner_tests
    Ω F hF.continuousOn htest
  have hFc (i : Fin n) : ContDiffOn ℝ 1 (fun x ↦ F x i) (Ω : Set (Space n)) :=
    ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hF).of_le (by simp)
  have hdiv := Nonlinear.classical_component_divergence_eq_zero_of_weak
    (Ω : Set (Space n)) Ω.isOpen (fun i x ↦ F x i) hFc hweak
  apply (harmonic_iff_linearizedDivergence_zero hn Ω.isOpen p hp γ (gradient u) hγ
    (NonlinearRegularity.gradient_contDiffOn_infty (Ω : Set (Space n)) Ω.isOpen u hu)
    hγpos hne u hu).mpr
  exact hdiv

end WeightedCalderon.ConductivityMetric
