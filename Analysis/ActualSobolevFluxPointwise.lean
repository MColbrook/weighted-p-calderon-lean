module

public import SobolevFluxPointwise
public import ActualC1LinearizedFlux
public import WeakPiolaC1Amplitude

/-!
# The actual finite-ansatz nonlinear remainder represented by the Sobolev flux

Every coefficient equality below is extracted from ActualCoefficientRows,
which is constructed from the true corrected coordinates. The only scalar
composition agreement is exactly the proved small-ball agreement of the
uniform Sobolev construction. The unknown is a genuine C¹ representative.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff InnerProductSpace

variable {n k : ℕ}

theorem HasWholeTopRows.base_ae {d r : ℕ} [NeZero d]
    {A : WholeTop d r} {f : Space d → ℝ} (hA : HasWholeTopRows A f) :
    baseRepresentative A =ᵐ[volume] f := by
  simpa only [baseRepresentative, baseIndex_toList, iteratedCoordinateDerivative] using hA (baseIndex d r)

def actualNonlinearRemainderFluxField (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hs : |h| < C.radius) (g : Space (n + 2) → ℝ)
    (y : Space (n + 2)) : Space (n + 2) :=
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh hs
  actualTransformedRelativeFlux p hp ell theta C c h hh hs (fun z => app z + g z) y -
    actualTransformedRelativeFlux p hp ell theta C c h hh hs app y -
      actualC1LinearizedFluxField p hp ell theta C v M c h hh hs g y

set_option maxHeartbeats 1000000 in
theorem actualSobolevRemainderFlux_ae
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (M : ℕ) (c χ : Space (n + 2) → ℝ)
    (hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (h : ℝ) (hh : 0 < h) (hs : |h| < C.radius)
    (B : FluxCoefficientGraphs (n + 2) k)
    (hrows : ActualCoefficientRows p hp ell theta C v M c χ h hh hs B)
    (U : WholeHk (n + 2) (k + 2))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hpower : baseRepresentative
      (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U))) =ᵐ[volume]
      (fun x => (1 + baseRepresentative
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U)) x) ^ ((p - 2) / 2) - 1))
    (u : Space (n + 2) → ℝ) (hu : ContDiff ℝ 1 u)
    (hurep : u =ᵐ[volume] baseRepresentative U) :
    ∀ᵐ Y ∂volume, χ (h • Y) = 1 →
      actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hs (h • Y) ≠ 0 →
        ∀ i : Fin (n + 2),
          baseRepresentative (sobolevRemainderFlux hk p 0 f hf hf0 B U i) Y =
            actualNonlinearRemainderFluxField p hp ell theta C v M c h hh.ne' hs
              (amplitudeRescale h u) (h • Y) i := by
  classical
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hs
  let J := fun Y : Space (n + 2) => fderiv ℝ (correctedFlatten n p hp h ell theta) (X (h • Y))
  let Q := fun Y : Space (n + 2) =>
    actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hs (h • Y)
  let w := fun Y : Space (n + 2) => Real.exp (c (X (h • Y))) / (J Y).det
  let S : Set (Space (n + 2)) := {Y | χ (h • Y) = 1}
  have hJ (i j : Fin (n + 2)) : ∀ᵐ Y ∂volume, Y ∈ S →
      baseRepresentative (B.J i j) Y = J Y (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i := by
    filter_upwards [(hrows.1 i j).base_ae] with Y hY
    intro hχ
    simpa only [actualCoefficientFunction, show χ (h • Y) = 1 from hχ, one_mul, J, X] using hY
  have hq (i : Fin (n + 2)) : ∀ᵐ Y ∂volume, Y ∈ S → baseRepresentative (B.q i) Y = Q Y i := by
    filter_upwards [(hrows.2.1 i).base_ae] with Y hY
    intro hχ
    simpa only [actualCoefficientFunction, show χ (h • Y) = 1 from hχ, one_mul, Q] using hY
  have hg : ∀ᵐ Y ∂volume, Y ∈ S → baseRepresentative B.g Y = ‖Q Y‖ ^ (-2 : ℝ) := by
    filter_upwards [hrows.2.2.1.base_ae] with Y hY
    intro hχ
    simpa [actualCoefficientFunction, show χ (h • Y) = 1 from hχ, Q] using hY
  have ha : ∀ᵐ Y ∂volume, Y ∈ S → baseRepresentative B.a Y = ‖Q Y‖ ^ (p - 2) := by
    filter_upwards [hrows.2.2.2.1.base_ae] with Y hY
    intro hχ
    simpa [actualCoefficientFunction, show χ (h • Y) = 1 from hχ, Q] using hY
  have hw : ∀ᵐ Y ∂volume, Y ∈ S → baseRepresentative B.w Y = w Y := by
    filter_upwards [hrows.2.2.2.2.1.base_ae] with Y hY
    intro hχ
    simpa [actualCoefficientFunction, show χ (h • Y) = 1 from hχ, w, J, X] using hY
  have hid := sobolevRemainderFlux_ae hk p 0 f hf hf0 B U hpower u hu hurep S J Q w hJ hq hg ha hw
  filter_upwards [hid] with Y hY
  intro hχ hQ i
  have hYeq := hY hχ i
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hs
  have hgdiff : ContDiff ℝ 1 (amplitudeRescale h u) := amplitudeRescale_contDiff h u hu
  have hrem := transformedFlux_amplitude_quadratic_remainder p
    (Real.exp (c (X (h • Y)))) (J Y).det h 0 (J Y) app (amplitudeRescale h u) (h • Y)
    (happ.differentiable (by simp) _) (hgdiff.differentiable (by norm_num) _) hQ
  rw [relativeGradient_amplitudeRescale_at_smul h hh.ne' 0 u hu Y] at hrem
  have htrue : actualNonlinearRemainderFluxField p hp ell theta C v M c h hh.ne' hs
      (amplitudeRescale h u) (h • Y) =
        w Y • J Y (factoredFluxRemainder p (Q Y)
          ((J Y).adjoint (relativeGradient 0 1 u Y))) := by
    simpa only [actualNonlinearRemainderFluxField, actualTransformedRelativeFlux,
      actualC1LinearizedFluxField, transformedLinearFluxField,
      relativeGradient_amplitudeRescale_at_smul h hh.ne' 0 u hu Y] using! hrem
  exact hYeq.trans (congrArg (fun V : Space (n + 2) => V i) htrue.symm)


end WeightedCalderon.Nonlinear
