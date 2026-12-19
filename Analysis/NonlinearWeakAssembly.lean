module

public import ActualSobolevFluxWeak
public import ActualBaselineResidualPairing
public import ContinuousFluxPairing
public import FluxWeakSum

/-!
# Actual weak nonlinear PDE from the literal Sobolev correction equation

The correction equation is the actual tested linear inverse equation with
baseline residual and the constructed Sobolev nonlinearity. The three weak
terms are identified and added, then the genuine C¹ Piola equivalence gives
the original weighted p-Laplace test equation. No nonlinear identification,
classical flux differentiability, or noncritical perturbed gradient is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option maxHeartbeats 2000000 in
theorem exists_actualSobolevCorrection_weak_equation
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
      ∀ u : Space (n + 2) → ℝ, ContDiff ℝ 1 u → u =ᵐ[volume] baseRepresentative U →
      ∀ T Pstar : Module.End ℝ (SmoothTest Ω),
      (∀ ξ : SmoothTest Ω, ∀ y ∈ Ω,
        actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs ξ y = T ξ y) →
      (∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ)) →
      (∀ φ : SmoothTest Ω,
        functionPairing (amplitudeRescale h u) (Pstar φ) =
          -functionPairing (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
            (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs)) φ -
          h ^ (n + 2) * functionPairing
            (baseRepresentative (fullSobolevNonlinearity hk p 0 f hf hf0
              B.J B.q B.g B.a B.w B.b U)) (fluxRescaledTest h hh.ne' φ)) →
      let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs
      let a := fun y => app y + amplitudeRescale h u y
      let q := fun y => kappa p * Real.exp
        (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
      NormalizedShiftedFluxTestPairings p h 0 Ω q
        (actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a) ∧
      ∀ φ : SmoothTest (homeomorphPreimageTestDomain
          (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω),
        (∫ x : Space (n + 2), ⟪actualOriginalRelativeFlux p hp ell theta c h a x,
          gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨ε0, he0, he0R, he01, hbaseline⟩ :=
    exists_actual_baselineResidual_weak_pairing p hp ell theta C v hv hvp M c hc K hK hΩK
  obtain ⟨ε1, he1, he1R, he11, hlinear⟩ :=
    exists_actual_C1_linearizedFlux_adjoint_bridge p hp ell theta C v hv hvp M c hc K hK hΩK
  obtain ⟨ε2, he2, he2R, he21, hnonlinear⟩ :=
    exists_actualSobolevRemainder_weak_pairing p hp ell theta C v hv hvp M c χ hc K hK hΩK hχ
  let ε := min ε0 (min ε1 ε2)
  have he : 0 < ε := lt_min he0 (lt_min he1 he2)
  have he0' : ε ≤ ε0 := min_le_left _ _
  have he1' : ε ≤ ε1 := (min_le_right _ _).trans (min_le_left _ _)
  have he2' : ε ≤ ε2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, he, he0'.trans_lt he0R, he0'.trans he01,
    fun k hk h hh hhε hs B hrows f hf hf0 U hpower u hu hurep T Pstar hT hPstar hsolve => ?_⟩
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs
  let g := amplitudeRescale h u
  let a := fun y => app y + g y
  let q : Space (n + 2) → ℝ := fun y => kappa p * Real.exp
    (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y))
  let F0 := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs app
  let F1 := actualC1LinearizedFluxField p hp ell theta C v M c h hh.ne' hs g
  let Fa := actualTransformedRelativeFlux p hp ell theta C c h hh.ne' hs a
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hs
  have hg : ContDiff ℝ 1 g := amplitudeRescale_contDiff h u hu
  have ha : ContDiff ℝ 1 a := (happ.of_le (by norm_num)).add hg
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n + 2) => kappa p)).mul
      (hc.comp (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hs)).exp
  have hqn : ∀ y, q y ≠ 0 := fun y => mul_ne_zero (kappa_pos p hp).ne' (Real.exp_ne_zero _)
  have hF0 : Continuous F0 := actualTransformedRelativeFlux_continuous_of_contDiff_one
    p hp ell theta C c hc h hh.ne' hs app (happ.of_le (by norm_num))
  have hz (φ : SmoothTest Ω) :
      (∫ y : Space (n + 2), normalizedVectorFluxTestIntegrand p h 0 q Fa φ y) = 0 := by
    have hb := hbaseline h hh (hhε.trans he0') hs φ
    have hl := hlinear h hh (hhε.trans he1') hs T Pstar hT hPstar g hg φ
    have hn := hnonlinear k hk h hh (hhε.trans he2') hs B hrows f hf hf0 U hpower u hu hurep φ
    have hI0 := normalizedVectorFluxTestIntegrand_integrable_of_continuous p h 0 q hq hqn F0 hF0 φ
    have hsum := normalizedVectorFluxTest_remainder_pairing p h 0 q Fa F0 F1 φ hI0 hl.1 hn.1
    have hsumEq := hsum.2
    have hRfun : (fun y => Fa y - F0 y - F1 y) =
        actualNonlinearRemainderFluxField p hp ell theta C v M c h hh.ne' hs (amplitudeRescale h u) := rfl
    rw [hRfun, hb, hl.2, hn.2] at hsumEq
    have hc := hsolve φ
    linarith
  have hnorm : NormalizedShiftedFluxTestPairings p h 0 Ω q Fa := by
    intro φ hφ hc hsupp
    let ψ : SmoothTest Ω := ⟨φ, hφ, hc, hsupp⟩
    have hzero := hz ψ
    change (∫ y : Space (n + 2), -⟪Fa y, h • gradient (fun z => φ z / q z) y -
      ((p - 1) * (φ y / q y)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0⟫_ℝ) = 0 at hzero
    rw [integral_neg] at hzero
    exact neg_eq_zero.mp hzero
  refine ⟨hnorm, ?_⟩
  exact (actual_normalized_nonlinear_weak_equation_iff_of_differentiable p hp ell theta C c hc
    h hh hs a (ha.differentiable (by norm_num)) Ω).mpr hnorm


end WeightedCalderon.Nonlinear
