module

public import NonlinearWeakAssembly
public import SobolevGradientNoncritical
public import ContinuousWeakFlux
public import AmplitudeRepresentativePairing
public import PerturbedModel

/-!
# Actual smooth noncritical wave from the literal Sobolev correction equation

This assembles the checked weak Piola identity, the constructed classical
Sobolev representative and its true gradient lower bound, then applies the
already proved noncritical C2-to-smooth bootstrap. The tested correction
equation remains an explicit input; existence of its fixed-point solution
is a separate theorem. No such input is hidden in an axiom or field.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n k : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2500000 in
theorem exists_smooth_noncritical_wave_of_tested_sobolev_correction
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j))
    (M : ℕ) (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) (hχ : ∀ y ∈ Ω, χ y = 1)
    (hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (hm : 3 + (n + 2) / 2 ≤ k + 2) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
      ∀ B : FluxCoefficientGraphs (n + 2) k,
      ActualCoefficientRows p hp ell theta C v M c χ h hh hs B →
      ∀ f : ℝ → ℝ, ∀ hf : ContDiff ℝ ∞ f, ∀ hf0 : f 0 = 0,
      ∀ U : WholeHk (n + 2) (k + 2), ‖U‖ ≤ δ →
      (baseRepresentative (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U))) =ᵐ[volume]
        (fun Y => (1 + baseRepresentative
          (sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U)) Y) ^ ((p - 2) / 2) - 1)) →
      ∀ q : SmoothTestCoefficients (n + 2),
      (∀ ξ : SmoothTest Ω, ∀ y ∈ Ω,
        actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs ξ y =
          perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) q ξ y) →
      (∀ φ : SmoothTest Ω,
        functionPairing (amplitudeRescale h (baseRepresentative U))
          (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) q φ) =
          -functionPairing (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
            (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs)) φ -
          h ^ (n + 2) * functionPairing
            (baseRepresentative (fullSobolevNonlinearity hk p 0 f hf hf0
              B.J B.q B.g B.a B.w B.b U)) (fluxRescaledTest h hh.ne' φ)) →
      ∃ u : Space (n + 2) → ℝ, ContDiff ℝ 2 u ∧
        u =ᵐ[volume] baseRepresentative U ∧
        let a := fun y => actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs y +
          amplitudeRescale h u y
        let w := actualComposedRelativeWave p hp ell theta h a
        let V := homeomorphPreimageTestDomain
          (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω
        ContDiffOn ℝ ∞ w (V : Set (Space (n + 2))) ∧
        (∀ y ∈ K, waveAmplitude h 0 y / 8 <
          ‖gradient w (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖) ∧
        (∀ x ∈ V, gradient w x ≠ 0) ∧
        ∀ φ : SmoothTest V,
          (∫ x : Space (n + 2), ⟪flux p (Real.exp (c x)) (gradient w x),
            gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨ε0, he0, he0R, he01, hweak⟩ :=
    exists_actualSobolevCorrection_weak_equation p hp ell theta C v hv hvp M c χ hc K hK hΩK hχ
  obtain ⟨ε1, δ, he1, he1R, he11, hδ, hδ1, hrep⟩ :=
    exists_actualSobolev_noncritical_representatives p hp ell theta C v hv hvp M K hK hk hm
  let ε := min ε0 ε1
  refine ⟨ε, δ, lt_min he0 he1, (min_le_left _ _).trans_lt he0R,
    (min_le_left _ _).trans he01, hδ, hδ1,
    fun h hh hhε hs B hrows f hf hf0 U hU hpower q hq hsolve => ?_⟩
  obtain ⟨u, hu, hurep, hgradient⟩ := hrep U hU
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs
  let a := fun y => app y + amplitudeRescale h u y
  let w := actualComposedRelativeWave p hp ell theta h a
  let V := homeomorphPreimageTestDomain
    (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω
  have hsolve_u (φ : SmoothTest Ω) :
      functionPairing (amplitudeRescale h u)
        (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) q φ) =
      -functionPairing (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs app) φ -
        h ^ (n + 2) * functionPairing
          (baseRepresentative (fullSobolevNonlinearity hk p 0 f hf hf0
            B.J B.q B.g B.a B.w B.b U)) (fluxRescaledTest h hh.ne' φ) := by
    rw [functionPairing_amplitudeRescale_congr h hh.ne' hurep]
    exact hsolve φ
  have hw := hweak k hk h hh (hhε.trans (min_le_left _ _)) hs B hrows f hf hf0 U hpower
    u (hu.of_le (by norm_num)) hurep
    (perturbedProductModel p h 0 1 (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) q)
    (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
      (flattenedModelCoefficient_contDiff p) q) hq
    (perturbedProductModel_pairing_adjoint p h 0 1 (flattenedModelCoefficient p)
      (flattenedModelCoefficient_contDiff p) q) hsolve_u
  have hwtest : ∀ φ : SmoothTest V,
      (∫ x : Space (n + 2), ⟪flux p (Real.exp (c x)) (gradient w x),
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := hw.2
  have hbound : ∀ y ∈ K, waveAmplitude h 0 y / 8 <
      ‖gradient w (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ :=
    hgradient h hh (hhε.trans (min_le_right _ _)) hs
  have hne : ∀ x ∈ V, gradient w x ≠ 0 := by
    intro x hx
    let y := correctedFlatten n p hp h ell theta x
    have hy : y ∈ Ω := hx
    have hb := hbound y (hΩK hy)
    rw [correctedFlatten_left_inverse n p hp ell theta C h hh.ne' hs x] at hb
    apply norm_pos_iff.mp
    exact (div_pos (waveAmplitude_pos h hh 0 y) (by norm_num : (0 : ℝ) < 8)).trans hb
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hs
  have ha : ContDiff ℝ 2 a := (happ.of_le (by norm_num)).add (amplitudeRescale_contDiff h u hu)
  have hExp : ContDiff ℝ 2 (fun y : Space (n + 2) => Real.exp (waveCoordinate 0 y / h)) :=
    ((waveCoordinate (0 : Fin (n + 2))).contDiff.div_const h).exp
  have hwC2 : ContDiff ℝ 2 w := (hExp.mul ha).comp
    ((correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth).of_le (by norm_num))
  refine ⟨u, hu, hurep, ?_, hbound, hne, hwtest⟩
  exact contDiffOn_infty_of_noncritical_gradient_tests V p hp (fun x => Real.exp (c x)) w hc.exp
    (fun x _ => Real.exp_pos _) hwC2 hne hwtest


end WeightedCalderon.Nonlinear
