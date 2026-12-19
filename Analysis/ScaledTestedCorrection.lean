module

public import RescaledTestedCorrection
public import ScaledQuadraticCorrection

/-!
# Construct the actual tested correction from proved inverse/nonlinear bounds

The Banach fixed point is constructed by ScaledQuadraticCorrection. The
actual preserved physical L2 realization then proves the literal adjoint
test equation. The result retains both the invariant-ball radius and the
sharp h^(q-1) correction bound; no PDE solution is an input.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions

variable {n k : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem correctionScaleBall_le_radius (C D L δ h : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 < δ) (hh : 0 ≤ h)
    (hh0 : h ≤ correctionScaleThreshold C D L δ) :
    (2 * C * D + 1) * h ^ 2 ≤ δ := by
  let A := 2 * C * D + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ / (A + 1) := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmul : h * (A + 1) ≤ δ := (le_div_iff₀ (by linarith : 0 < A + 1)).mp hhδ
  have hsq : h ^ 2 ≤ h := by nlinarith
  exact (mul_le_mul_of_nonneg_left hsq hA.le).trans (by nlinarith)

set_option maxHeartbeats 1500000 in
theorem exists_scaled_tested_sobolev_correction
    (C D L δ q h : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hq : 3 ≤ q) (hh : 0 < h)
    (hh0 : h ≤ correctionScaleThreshold C D L δ)
    (T : WholeHk n k →L[ℝ] DerivLp n 2 Set.univ)
    (R : WholeHk n k →L[ℝ] WholeHk n (k + 2))
    (hRbase : ∀ F : WholeHk n k,
      wkpBaseCoordinateCLM
        (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (R F)) =
        T (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F))
    (hR : ‖R‖ ≤ C / h)
    (Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ F : WholeHk n k, ∀ φ : SmoothTest Ω,
      functionPairing (T F : Space n → ℝ) (Pstar φ) = functionPairing (baseRepresentative F) φ)
    (F : WholeHk n k) (f : Space n → ℝ)
    (hF : ∀ᵐ x ∂volume, x ∈ Ω → baseRepresentative F x = f x)
    (hFnorm : ‖dilationWkpCLM (by norm_num) h hh.ne' F‖ ≤ D * h ^ q)
    (N : WholeHk n (k + 2) → WholeHk n k) (hN0 : N 0 = 0)
    (hN : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ U V : WholeHk n (k + 2),
      ‖U‖ ≤ ρ → ‖V‖ ≤ ρ → ‖N U - N V‖ ≤ L * ρ * ‖U - V‖) :
    ∃ U : WholeHk n (k + 2), ‖U‖ ≤ (2 * C * D + 1) * h ^ 2 ∧
      ‖U‖ ≤ 2 * C * D * h ^ (q - 1) ∧ ‖U‖ ≤ δ ∧
      U = -R (dilationWkpCLM (by norm_num) h hh.ne' F + N U) ∧
      ∀ φ : SmoothTest Ω,
        functionPairing (amplitudeRescale h (baseRepresentative U)) (Pstar φ) =
          -functionPairing f φ - h ^ n * functionPairing (baseRepresentative (N U)) (fluxRescaledTest h hh.ne' φ) := by
  obtain ⟨U, hball, hsharp, hfix, huniq⟩ := exists_scaled_quadratic_correction C D L δ q h
    hC hD hL hδ hq hh hh0 R N (dilationWkpCLM (by norm_num) h hh.ne' F) hR hFnorm hN0 hN
  exact ⟨U, hball, hsharp, hball.trans (correctionScaleBall_le_radius C D L δ h hC hD hδ hh.le hh0),
    hfix, tested_equation_of_rescaled_fixed_point h hh T R hRbase Pstar hT F f hF N U hfix⟩


end WeightedCalderon.Nonlinear
