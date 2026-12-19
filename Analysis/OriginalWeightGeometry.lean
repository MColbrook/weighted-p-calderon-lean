module

public import OriginalWeightLocalization
public import FixedCorrectedTarget

/-!
# Original local-weight data with fixed corrected-coordinate coverage

The compact logarithm and fixed physical neighbourhood are chosen first,
before the finite ansatz and its phase control. Every actual compact slow
phase family then has a fixed bounded target domain covering that physical
neighbourhood for all sufficiently small h. No geometry hypothesis is
supplied to the resulting source-entry construction.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_original_weight_fixed_coordinate_data (p : ℝ) (hp : 1 < p)
    (O : Set (Space (n + 2))) (hO : IsOpen O)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hKO : K ⊆ O)
    (γ : Space (n + 2) → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (c : Space (n + 2) → ℝ) (U : TopologicalSpace.Opens (Space (n + 2))),
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ O ∧
      K ⊆ (U : Set (Space (n + 2))) ∧ IsCompact (closure (U : Set (Space (n + 2)))) ∧
      closure (U : Set (Space (n + 2))) ⊆ O ∧
      (∀ x ∈ closure (U : Set (Space (n + 2))), Real.exp (c x) = γ x) ∧
      ∀ (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta),
        HasUniformCompactSlowSupport ell → HasUniformCompactSlowSupport theta →
        ∃ (V : TopologicalSpace.Opens (Space (n + 2))) (ε : ℝ),
          IsCompact (closure (V : Set (Space (n + 2)))) ∧ 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
          ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
            closure (U : Set (Space (n + 2))) ⊆
              (homeomorphPreimageTestDomain
                (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) V : Set (Space (n + 2))) := by
  obtain ⟨c, U, hc, hcc, hcs, hKU, hUc, hUO, hmatch, hexp, hpos⟩ :=
    exists_compact_log_fixed_domain O hO K hK hKO γ hγ hγpos
  refine ⟨c, U, hc, hcc, hcs, hKU, hUc, hUO, hmatch, fun ell theta C hellc hthetac => ?_⟩
  obtain ⟨V, ε, hVc, he, heR, he1, hcover⟩ := exists_fixed_corrected_target p hp ell theta C hellc hthetac
    (closure (U : Set (Space (n + 2)))) hUc
  exact ⟨V, ε, hVc, he, heR, he1, fun h hh hhε hs => (hcover h hh hhε hs).1⟩

theorem smooth_noncritical_original_weight_restrict (p : ℝ)
    (U V : TopologicalSpace.Opens (Space (n + 2)))
    (hUV : (U : Set (Space (n + 2))) ⊆ (V : Set (Space (n + 2))))
    (c γ w : Space (n + 2) → ℝ) (hmatch : ∀ x ∈ U, Real.exp (c x) = γ x)
    (hw : ContDiffOn ℝ ∞ w (V : Set (Space (n + 2))))
    (hne : ∀ x ∈ V, gradient w x ≠ 0)
    (heq : ∀ φ : SmoothTest V,
      (∫ x : Space (n + 2), ⟪flux p (Real.exp (c x)) (gradient w x),
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) :
    ContDiffOn ℝ ∞ w (U : Set (Space (n + 2))) ∧
      (∀ x ∈ U, gradient w x ≠ 0) ∧
      ∀ φ : SmoothTest U,
        (∫ x : Space (n + 2), ⟪flux p (γ x) (gradient w x),
          gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := by
  refine ⟨hw.mono hUV, fun x hx => hne x (hUV hx), ?_⟩
  exact weighted_gradient_test_equation_restrict_of_weight_eq p U V hUV γ
    (fun x => Real.exp (c x)) w (fun x hx => (hmatch x hx).symm) heq


end WeightedCalderon.Nonlinear
