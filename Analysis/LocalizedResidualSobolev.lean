module

public import CompactSmoothSobolevBounds
public import LocalizedTransformedResidual

/-!
# The actual localized nonlinear residual in the actual whole-space Sobolev graph

For every finite approximation order M, the function χ times the literal
transformed nonlinear residual defines an H^r element for every r. The sum
of the L² norms of its scaled weak derivatives is O(h^(M+1)), with a constant
independent of h. The input contains no Sobolev membership or norm estimate.
The cutoff support is fixed, so the support-volume factor is independent of h.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

theorem exists_localized_actual_finite_transformedResidual_sobolev (p : ℝ) (hp : 1 < p)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (Ksource Ktarget : Set (Space (n + 2))) (hKs : IsCompact Ksource) (hKt : IsCompact Ktarget)
    (hAvg : MapsTo (euclideanAverageInverseCLM n p) Ktarget Ksource) (M : ℕ)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχK : tsupport χ ⊆ Ktarget) :
    ∃ d : SmoothProfileCoefficients (Fin (n + 2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      ∃ (C : SlowCoordinateControl 0 1 ell theta) (ε : ℝ),
        0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ r : ℕ,
        ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ u : WkpSpaceOn (n + 2) r (2 : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) r,
            ((u : WkpAmbientOn (n + 2) r (2 : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume]
              iteratedCoordinateDerivative a.toList
                (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
                  (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y)) ∧
          wholeScaledSobolevSum h u ≤ D * h ^ (M + 1) := by
  obtain ⟨d, C, B, ε, hε, hεR, hε1, hB, hBp, hBs, hglobal, hregular, hderiv⟩ :=
    exists_localized_actual_finite_transformedResidual p hp c hc Ksource Ktarget
      hKs hKt hAvg M χ hχ hχc hχK
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  refine ⟨d, C, ε, hε, hεR, hε1, fun r => ?_⟩
  obtain ⟨D0, hD0, hD⟩ := hderiv r
  let D := (Fintype.card (DerivIndex (n + 2) r) : ℝ) * D0 * compactL2VolumeFactor (tsupport χ)
  have hDpos : 0 ≤ D := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD0)
    (compactL2VolumeFactor_nonneg _)
  refine ⟨D, hDpos, fun h hh hhε hsmall => ?_⟩
  let f : Space (n + 2) → ℝ := fun y => χ y *
    actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
      (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y
  have hf : ContDiff ℝ ∞ f := (hregular h hh hhε hsmall).1
  have hs : tsupport f ⊆ tsupport χ := tsupport_mul_subset_left
  have hb (a : DerivIndex (n + 2) r) (y : Space (n + 2)) :
      |h| ^ a.toList.length * |iteratedCoordinateDerivative a.toList f y| ≤ D0 * h ^ (M + 1) := by
    have hbound := hD h hh hhε hsmall a.toList.length a.toList_length_le a.toList.get y
    simpa only [List.ofFn_get, abs_mul, abs_pow, abs_of_pos hh] using hbound
  obtain ⟨u, hrows, hrowBound, hsum⟩ := exists_wholeSobolev_scaled_rows_of_bound
    (tsupport χ) hχc f hf hs h (D0 * h ^ (M + 1))
      (mul_nonneg hD0 (pow_nonneg hh.le _)) hb
  refine ⟨u, hrows, ?_⟩
  calc
    wholeScaledSobolevSum h u ≤
        (Fintype.card (DerivIndex (n + 2) r) : ℝ) * (D0 * h ^ (M + 1)) *
          compactL2VolumeFactor (tsupport χ) := hsum
    _ = D * h ^ (M + 1) := by dsimp [D]; ring

end WeightedCalderon.Profile
