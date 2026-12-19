module

public import NormalizedFluxLocality

/-!
# Exact addition of baseline, linearized and nonlinear weak flux pairings

The weak integral is linear in the actual vector flux. The remainder is
literally total flux minus baseline flux minus linearized flux. All three
integrabilities are retained when the weak terms are assembled.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem normalizedVectorFluxTestIntegrand_remainder_identity
    (p h : ℝ) (axis : Fin n) (q : Space n → ℝ)
    (F G H : Space n → Space n) (φ : SmoothTest Ω) (x : Space n) :
    normalizedVectorFluxTestIntegrand p h axis q F φ x =
      normalizedVectorFluxTestIntegrand p h axis q G φ x +
        normalizedVectorFluxTestIntegrand p h axis q H φ x +
          normalizedVectorFluxTestIntegrand p h axis q (fun y => F y - G y - H y) φ x := by
  simp only [normalizedVectorFluxTestIntegrand, inner_sub_left]
  ring

theorem normalizedVectorFluxTest_remainder_pairing
    (p h : ℝ) (axis : Fin n) (q : Space n → ℝ)
    (F G H : Space n → Space n) (φ : SmoothTest Ω)
    (hG : Integrable (normalizedVectorFluxTestIntegrand p h axis q G φ) volume)
    (hH : Integrable (normalizedVectorFluxTestIntegrand p h axis q H φ) volume)
    (hR : Integrable (normalizedVectorFluxTestIntegrand p h axis q
      (fun y => F y - G y - H y) φ) volume) :
    Integrable (normalizedVectorFluxTestIntegrand p h axis q F φ) volume ∧
      (∫ x : Space n, normalizedVectorFluxTestIntegrand p h axis q F φ x) =
        (∫ x : Space n, normalizedVectorFluxTestIntegrand p h axis q G φ x) +
          (∫ x : Space n, normalizedVectorFluxTestIntegrand p h axis q H φ x) +
            (∫ x : Space n, normalizedVectorFluxTestIntegrand p h axis q
              (fun y => F y - G y - H y) φ x) := by
  have heq : normalizedVectorFluxTestIntegrand p h axis q F φ =
      fun x => normalizedVectorFluxTestIntegrand p h axis q G φ x +
        normalizedVectorFluxTestIntegrand p h axis q H φ x +
          normalizedVectorFluxTestIntegrand p h axis q (fun y => F y - G y - H y) φ x := by
    funext x
    exact normalizedVectorFluxTestIntegrand_remainder_identity p h axis q F G H φ x
  rw [heq]
  refine ⟨(hG.add hH).add hR, ?_⟩
  have hadd := (integral_add (hG.add hH) hR).trans
    (congrArg (fun r : ℝ => r + ∫ x : Space n,
      normalizedVectorFluxTestIntegrand p h axis q (fun y => F y - G y - H y) φ x)
        (integral_add hG hH))
  simpa only [Pi.add_apply] using! hadd


end WeightedCalderon.CompactTest
