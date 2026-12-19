module

public import ActualTransformedLinearOperator
public import OriginalL2Inverse
public import ModelCoefficient

/-!
# L2 solvability for the actual transformed linearization at the finite ansatz

The coefficients, perturbation estimates and model link are constructed
from the actual finite correctors, corrected coordinates and smooth weight.
The output is a genuine bounded linear L2 right inverse with the displayed
distributional integral identity. Interior higher Sobolev regularity is
not asserted by this theorem.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

theorem flattenedModelCoefficient_eq_product (p s : ℝ) :
    flattenedModelCoefficient p s = productModelCoefficient p (kappa p) s := by
  unfold flattenedModelCoefficient productModelCoefficient
  ring

theorem exists_actual_transformedLinearized_L2_inverse (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ (q : ℝ → SmoothTestCoefficients (n + 2)) (h0 CI : ℝ),
      0 < h0 ∧ h0 < C.radius ∧ h0 ≤ 1 ∧ 0 < CI ∧
      ∃ R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω),
        ∀ h : ℝ, ∀ hh : 0 < h, h ≤ h0 →
          ‖R h‖ ≤ CI / h ∧
          (∀ hsmall : |h| < C.radius, ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
            actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hsmall
              (φ : Space (n + 2) → ℝ) y =
                perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
                  (flattenedModelCoefficient_contDiff p) (q h) φ y) ∧
          (∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
            (∫ y, R h f y *
              perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
                (flattenedModelCoefficient_contDiff p) (q h) φ y
              ∂volume.restrict (Ω : Set (Space (n + 2)))) =
                ∫ y, f y * φ y ∂volume.restrict (Ω : Set (Space (n + 2)))) := by
  obtain ⟨q, δ, B, hδ, hδR, hδ1, hB, hq, hop⟩ :=
    exists_actual_transformedLinearized_test_operator p hp ell theta C v hv hvp M c hc K hK hΩK
  obtain ⟨L0, hL0⟩ := hK.exists_bound_of_continuousOn
    (waveCoordinate (0 : Fin (n + 2))).continuous.continuousOn
  let L : ℝ := max 1 L0
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hslab : ∀ x ∈ Ω, |x (0 : Fin (n + 2))| ≤ L := by
    intro x hx
    have hb := (hL0 x (hΩK hx)).trans (le_max_right 1 L0)
    simpa only [Real.norm_eq_abs, waveCoordinate_apply] using! hb
  have hlower : ∀ s, modelEllipticityLower p ≤ flattenedModelCoefficient p s := by
    intro s
    rw [flattenedModelCoefficient_eq_product]
    exact (productModelCoefficient_bounds p (kappa p) s).1
  have hupper : ∀ s, |flattenedModelCoefficient p s| ≤ modelEllipticityUpper p := by
    intro s
    rw [flattenedModelCoefficient_eq_product]
    exact productModelCoefficient_abs_le p hp (kappa p) s
  obtain ⟨h0, CI, hh0, hh0δ, hCI, R, hR⟩ :=
    exists_uniform_L2_rightInverse p L (lt_trans zero_lt_one hp) hL 0 1
      (waveFirst_ne_second n) hslab (flattenedModelCoefficient p)
      (flattenedModelCoefficient_contDiff p)
      (modelEllipticityLower p) (modelEllipticityUpper p)
      (modelEllipticityLower_pos p hp) (modelEllipticityUpper_nonneg p)
      hlower hupper q B δ hB hδ hq
  refine ⟨q, h0, CI, hh0, lt_of_le_of_lt hh0δ hδR, hh0δ.trans hδ1, hCI, R, ?_⟩
  intro h hh hh0
  have hr := hR h hh hh0
  exact ⟨hr.1, fun hsmall φ y hy => hop h hh (hh0.trans hh0δ) hsmall φ y hy, hr.2⟩


end

end WeightedCalderon.Profile
