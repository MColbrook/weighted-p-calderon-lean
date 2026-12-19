module

public import WaveWeightedWeakEquation
public import WeakNonlinearPiolaEquation

/-!
# The exact normalized nonlinear equation in genuine compact-test form

The exponential factor and the positive κγ factor are removed by actual
bijections on smooth compact tests. Together with weak Piola and proved
local integrability this gives source (6.3) even at critical gradients.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def NormalizedShiftedFluxTestPairings (p h : ℝ) (a : Fin n) (U : Set (Space n))
    (q : Space n → ℝ) (F : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x : Space n, ⟪F x, h • gradient (fun y => φ y / q y) x -
      ((p - 1) * (φ x / q x)) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ) = 0

theorem shiftedFluxTestPairings_iff_normalized (p h : ℝ) (a : Fin n)
    (U : Set (Space n)) (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F : Space n → Space n) :
    ShiftedFluxTestPairings p h a U F ↔ NormalizedShiftedFluxTestPairings p h a U q F := by
  constructor
  · intro hS φ hφ hc hs
    obtain ⟨hψ, hψc, hψU⟩ := testConditions_div_smooth_nonzero U q φ hq hqn hφ hc hs
    exact hS (fun y => φ y / q y) hψ hψc hψU
  · intro hN ψ hψ hc hs
    let φ : Space n → ℝ := fun x => q x * ψ x
    have hφ : ContDiff ℝ ∞ φ := hq.mul hψ
    have hφc : HasCompactSupport φ := hc.mul_left
    have hφU : tsupport φ ⊆ U := tsupport_mul_subset_right.trans hs
    have hz := hN φ hφ hφc hφU
    have hquot (x : Space n) : φ x / q x = ψ x := by
      change q x * ψ x / q x = ψ x
      field_simp [hqn x]
    simp_rw [hquot] at hz
    exact hz

theorem actual_normalized_nonlinear_weak_equation_iff (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (Ω : TopologicalSpace.Opens (Space (n + 2))) :
    (∀ φ : SmoothTest (homeomorphPreimageTestDomain
        (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hsmall) Ω),
      (∫ x : Space (n + 2), ⟪actualOriginalRelativeFlux p hp ell theta c h f x,
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) ↔
    NormalizedShiftedFluxTestPairings p h 0 Ω
      (fun y => kappa p * Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)))
      (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f) := by
  let F := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hsmall f
  let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y))
  have hX := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hκ : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hκ.mul (hc.comp hX).exp
  have hqn (y) : q y ≠ 0 := mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have h1 := actual_relativeFlux_weak_zero_iff p hp ell theta C c h hh hsmall f hf Ω
  have h2 := vanishingFluxTestPairings_iff_smoothTests Ω (fun y => waveAmplitudePower p h 0 y • F y)
  exact (h1.trans h2.symm).trans
    ((vanishing_waveWeightedFlux_iff_shifted p h hh 0 Ω F).trans
      (shiftedFluxTestPairings_iff_normalized p h 0 Ω q hq hqn F))

end

end WeightedCalderon.Profile
