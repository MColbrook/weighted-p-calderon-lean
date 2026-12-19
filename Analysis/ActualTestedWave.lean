module

public import ScaledTestedCorrection
public import SobolevNoncriticalSolution
public import ActualUniformSobolevNonlinearity

/-!
# Construct the actual noncritical wave from an actual rescaled inverse

The scalar power extension, true coefficient graphs, nonlinear Lipschitz
bounds, Banach fixed point, literal tested equation, classical representative
and smooth noncritical wave are all constructed. Only the displayed actual
inverse realization/bound and the actual residual graph/bound remain inputs.
This conditional assembly is not the final raw-source existence theorem.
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

set_option maxHeartbeats 3000000 in
theorem exists_actual_noncritical_wave_of_rescaled_inverse
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j))
    (M : ℕ) (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (K : Set (Space (n + 2))) (hK : IsCompact K)
    (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) (hχone : ∀ y ∈ Ω, χ y = 1)
    (hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (hm : 3 + (n + 2) / 2 ≤ k + 2)
    (CI D qexp : ℝ) (hCI : 0 ≤ CI) (hD : 0 ≤ D) (hqexp : 3 ≤ qexp) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
      ∀ T : WholeHk (n + 2) k →L[ℝ] DerivLp (n + 2) 2 Set.univ,
      ∀ R : WholeHk (n + 2) k →L[ℝ] WholeHk (n + 2) (k + 2),
      (∀ F : WholeHk (n + 2) k,
        wkpBaseCoordinateCLM
          (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') (R F)) =
          T (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F)) →
      ‖R‖ ≤ CI / h →
      ∀ q : SmoothTestCoefficients (n + 2),
      (∀ ξ : SmoothTest Ω, ∀ y ∈ Ω,
        actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs ξ y =
          perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) q ξ y) →
      (∀ F : WholeHk (n + 2) k, ∀ φ : SmoothTest Ω,
        functionPairing (T F : Space (n + 2) → ℝ)
          (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
            (flattenedModelCoefficient_contDiff p) q φ) = functionPairing (baseRepresentative F) φ) →
      ∀ F : WholeHk (n + 2) k,
      (∀ᵐ y ∂volume, y ∈ Ω → baseRepresentative F y =
        actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
          (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs) y) →
      ‖dilationWkpCLM (by norm_num) h hh.ne' F‖ ≤ D * h ^ qexp →
      ∃ (U : WholeHk (n + 2) (k + 2)) (u : Space (n + 2) → ℝ),
        ‖U‖ ≤ 2 * CI * D * h ^ (qexp - 1) ∧ ContDiff ℝ 2 u ∧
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
  obtain ⟨εN, heN, heNR, heN1, hnonlinear⟩ :=
    exists_actual_uniform_fullNonlinearity p hp ell theta C v hv hvp M c χ hc hχ hχc
  obtain ⟨f, hf, hf0, δpower, L, δN, hδpower, hL, hδN, hδN1, hagree, hNL⟩ := hnonlinear k hk
  obtain ⟨εW, δW, heW, heWR, heW1, hδW, hδW1, hwave⟩ :=
    exists_smooth_noncritical_wave_of_tested_sobolev_correction
      p hp ell theta C v hv hvp M c χ hc K hK hΩK hχone hk hm
  let δ := min δN δW
  have hδ : 0 < δ := lt_min hδN hδW
  let ε := min εN (min εW (correctionScaleThreshold CI D L δ))
  refine ⟨ε, lt_min heN (lt_min heW (correctionScaleThreshold_pos CI D L δ hCI hD hL hδ)),
    (min_le_left _ _).trans_lt heNR, (min_le_left _ _).trans heN1, ?_⟩
  intro h hh hhε hs T R hRbase hR q hq hT F hF hFnorm
  have hhN : h ≤ εN := hhε.trans (min_le_left _ _)
  have hhW : h ≤ εW := hhε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhscale : h ≤ correctionScaleThreshold CI D L δ :=
    hhε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B, hrows, hN0, hTbound, hLip⟩ := hNL h hh hhN hs
  let N := fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b
  have hLipδ : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ U V : WholeHk (n + 2) (k + 2),
      ‖U‖ ≤ ρ → ‖V‖ ≤ ρ → ‖N U - N V‖ ≤ L * ρ * ‖U - V‖ := by
    intro ρ hρ hρδ U V hU hV
    exact hLip ρ hρ (hρδ.trans (min_le_left _ _)) U V hU hV
  obtain ⟨U, hball, hsharp, hUδ, hfix, htested⟩ :=
    exists_scaled_tested_sobolev_correction CI D L δ qexp h hCI hD hL hδ hqexp hh hhscale
      T R hRbase hR
      (perturbedProductModelFormalAdjoint p h 0 1 (flattenedModelCoefficient p)
        (flattenedModelCoefficient_contDiff p) q) hT F
      (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
        (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs)) hF hFnorm N hN0 hLipδ
  have hUδN : ‖U‖ ≤ δN := hUδ.trans (min_le_left _ _)
  have hUδW : ‖U‖ ≤ δW := hUδ.trans (min_le_right _ _)
  have hpower := hagree _ (hTbound U hUδN)
  obtain ⟨u, hu, hurep, hw, hbound, hne, hweak⟩ :=
    hwave h hh hhW hs B hrows f hf hf0 U hUδW hpower q hq htested
  exact ⟨U, u, hsharp, hu, hurep, hw, hbound, hne, hweak⟩


end WeightedCalderon.Nonlinear
