module

public import ActualSobolevFluxPointwise
public import SobolevWeakDivergence
public import NormalizedFluxRescaling

/-!
# The actual nonlinear Sobolev correction has the genuine weak flux action

A background lower bound is derived from the finite-ansatz periodic family.
The literal actual coefficient rows, true C¹ representative, actual graph
weak derivatives, and y=hY change of variables then identify the nonlinear
Sobolev correction with the genuine transformed nonlinear remainder. No
weak-divergence, Piola, Taylor or linearization identification is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option maxHeartbeats 1500000 in
theorem exists_actualSobolevRemainder_weak_pairing
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j))
    (M : ℕ) (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) (hχ : ∀ y ∈ Ω, χ y = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ k : ℕ, ∀ hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ),
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
      ∀ B : FluxCoefficientGraphs (n + 2) k,
      ActualCoefficientRows p hp ell theta C v M c χ h hh hs B →
      ∀ f : ℝ → ℝ, ∀ hf : ContDiff ℝ ∞ f, ∀ hf0 : f 0 = 0,
      ∀ U : WholeHk (n + 2) (k + 2),
      (baseRepresentative (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U))) =ᵐ[volume]
        (fun Y => (1 + baseRepresentative
          (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U)) Y) ^ ((p - 2) / 2) - 1)) →
      ∀ u : Space (n + 2) → ℝ, ContDiff ℝ 1 u →
      u =ᵐ[volume] baseRepresentative U → ∀ φ : SmoothTest Ω,
        let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
          (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
        let F := actualNonlinearRemainderFluxField p hp ell theta C v M c h hh.ne' hs
          (amplitudeRescale h u)
        Integrable (normalizedVectorFluxTestIntegrand p h 0 q F φ) volume ∧
          (∫ y : Space (n + 2), normalizedVectorFluxTestIntegrand p h 0 q F φ y) =
            h ^ (n + 2) * functionPairing
              (baseRepresentative (fullSobolevNonlinearity hk p 0 f hf hf0
                B.J B.q B.g B.a B.w B.b U)) (fluxRescaledTest h hh.ne' φ) := by
  obtain ⟨G, ε, hG, hGp, hε, hεR, hε1, hzero, hlower, hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M K hK
  refine ⟨ε, hε, hεR, hε1, fun k hk h hh hhε hs B hrows f hf hf0 U hpower u hu hurep φ => ?_⟩
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hs
  let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp (c (X y))
  let F := actualNonlinearRemainderFluxField p hp ell theta C v M c h hh.ne' hs
    (amplitudeRescale h u)
  let V := sobolevRemainderFlux hk p 0 f hf hf0 B U
  let Ωh := fluxRescaledDomain h Ω
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hs
  have hκ : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hκ.mul (hc.comp hX).exp
  have hqn : ∀ y, q y ≠ 0 := fun y => mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have hd : ContDiff ℝ ∞ (fun Y : Space (n + 2) => h • Y) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n + 2) => h)).smul contDiff_id
  have hqh : ContDiff ℝ ∞ (fun Y => q (h • Y)) := hq.comp hd
  have hQ (Y : Space (n + 2)) (hY : Y ∈ Ωh) :
      actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hs (h • Y) ≠ 0 := by
    have hbnd := hlower h (by rwa [abs_of_pos hh]) (h • Y) (hΩK hY) ((h • Y) 1 / h)
    rw [hvalue h hh hhε hs (h • Y) (hΩK hY)] at hbnd
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hbnd))
  have hFlux := actualSobolevRemainderFlux_ae p hp ell theta C v hv M c χ hk h hh hs
    B hrows U f hf hf0 hpower u hu hurep
  have hF : ∀ᵐ Y ∂volume, Y ∈ Ωh → ∀ i : Fin (n + 2),
      baseRepresentative (V i) Y = F (h • Y) i := by
    filter_upwards [hFlux] with Y hY
    intro hΩh
    exact hY (hχ (h • Y) hΩh) (hQ Y hΩh)
  have hb : ∀ᵐ Y ∂volume, Y ∈ Ωh → baseRepresentative B.b Y = (q (h • Y))⁻¹ := by
    filter_upwards [hrows.2.2.2.2.2.base_ae] with Y hY
    intro hΩh
    simpa [actualCoefficientFunction, hχ (h • Y) hΩh, q, X] using hY
  have hp := normalizedSobolevDivergence_flux_pairing (Ω := Ωh) p 0 B.b V
    (fun Y => q (h • Y)) hqh (fun Y => hqn (h • Y)) hb (fun Y => F (h • Y)) hF
    (fluxRescaledTest h hh.ne' φ)
  have heq : normalizedVectorFluxTestIntegrand p 1 0 (fun Y => q (h • Y))
      (fun Y => F (h • Y)) (fluxRescaledTest h hh.ne' φ) =
      (fun Y => normalizedVectorFluxTestIntegrand p h 0 q F φ (h • Y)) := by
    funext Y
    exact normalizedVectorFluxTestIntegrand_rescale p h hh.ne' 0 q hq hqn F φ Y
  refine ⟨(MeasureTheory.integrable_comp_smul_iff volume _ hh.ne').mp (heq ▸ hp.1), ?_⟩
  rw [integral_normalizedVectorFluxTest_rescale p h hh 0 q hq hqn F φ, hp.2]
  rfl


end WeightedCalderon.Nonlinear
