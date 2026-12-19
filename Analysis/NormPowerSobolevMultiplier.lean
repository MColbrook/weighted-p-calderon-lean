module

public import PeriodicSobolevMultiplier
public import SmoothNormPower

/-!
# Uniform actual W^{k,∞} norm-power multipliers on a noncritical cutoff region

Every power of the norm, including the inverse square, is represented by
an actual bounded Sobolev coefficient after y=hY. Noncriticality is required
only where the fixed compact cutoff is nonzero. A proved smooth norm-power
regularization makes the construction global without changing that literal
cutoff coefficient.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def rescaledCompactNormPowerFunction (b : Fin n) (χ : Space n → ℝ)
    (F : (Space n × ℝ) × ℝ → E) (r h : ℝ) (x : Space n) : ℝ :=
  χ (h • x) * ‖F ((h • x, waveCoordinate b x), h)‖ ^ r

theorem exists_uniform_rescaled_compact_normPower_wholeTopSobolev
    (b : Fin n) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → E) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F)
    (c ε : ℝ) (hc : 0 < c) (hε1 : ε ≤ 1)
    (hlower : ∀ h : ℝ, 0 < h → h ≤ ε → ∀ y ∈ tsupport χ, ∀ s : ℝ,
      c ≤ ‖F ((y, s), h)‖) (r : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε →
      ∃ A : WkpSpaceOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n)),
        (∀ a : DerivIndex n k,
          ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
            =ᵐ[volume] iteratedCoordinateDerivative a.toList
              (rescaledCompactNormPowerFunction b χ F r h)) ∧
        ‖A‖ ≤ D := by
  obtain ⟨S, hS, hSeq⟩ := Approximation.exists_smooth_normPower_regularization (E := E) r c hc
  let SF : (Space n × ℝ) × ℝ → ℝ := fun z => S (F z)
  have hSF : ContDiff ℝ ∞ SF := hS.comp hF
  have hSFp : IsFastPeriodicFamily T SF := by
    intro h y s
    exact congrArg S (hFp h y s)
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rescaled_compactPeriodic_wholeTopSobolev
    b χ hχ hχc SF hSF T hT hSFp k
  refine ⟨D, hD, fun h hh hhε => ?_⟩
  obtain ⟨A, hrows, hnorm⟩ := hbound h hh (hhε.trans hε1)
  have hfun : rescaledCompactPeriodicFunction b χ SF h =
      rescaledCompactNormPowerFunction b χ F r h := by
    funext x
    by_cases hz : χ (h • x) = 0
    · simp only [rescaledCompactPeriodicFunction, rescaledCompactNormPowerFunction, hz, zero_mul]
    · have hnormF := hlower h hh hhε (h • x) (subset_tsupport χ hz) (waveCoordinate b x)
      simp only [rescaledCompactPeriodicFunction, rescaledCompactNormPowerFunction, SF,
        hSeq _ hnormF]
  refine ⟨A, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

end WeightedCalderon.Profile
