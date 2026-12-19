module

public import ResidualDenominatorFamily
public import CoordinateDomains
public import ParametricCompositionBounds

/-!
# Every-order actual transformed residual estimates

A true smooth periodic denominator and the actual coordinate inverse
transfer the kernel-proved finite residual factorization. The next module
instantiates the factorization from the actual all-M induction.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ}

def correctedParametricPullback {G : Type} (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (A : (Space (n + 2) × ℝ) × ℝ → G) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : Space (n + 2)) : G :=
  A ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h)

theorem correctedParametricPullback_contDiff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℝ) (hp : 1 < p) (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (A : (Space (n + 2) × ℝ) × ℝ → G) (hA : ContDiff ℝ ∞ A)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    ContDiff ℝ ∞ (correctedParametricPullback p hp ell theta C A h hh hsmall) := by
  have hX := correctedFlattenInverse_contDiff n p hp ell theta C h hh hsmall
  have hs : ContDiff ℝ ∞ (fun y : Space (n + 2) => flattenInverse p (y 1 / h)) := by
    convert! (flattenInverse_contDiff p).comp ((waveCoordinate (1 : Fin (n + 2))).contDiff.div_const h) using 1
    funext y
    simp
  convert! hA.comp ((hX.prodMk hs).prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n + 2) => h))) using 1

theorem actual_transformedResidual_eventuallyEq_factoredFamily (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (U : Set (Space (n + 2))) (hU : IsOpen U)
    (R D : (Space (n + 2) × ℝ) × ℝ → ℝ)
    (hfactor : ∀ x ∈ U, ∀ s h : ℝ,
      profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h)‖ →
        independentApproximationResidual p h 0 1 c (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
          (profileFamilyAt (finiteProfileFamily p hp v M) h) (x, s) = h ^ (M + 1) * R ((x, s), h))
    (h : ℝ) (hh : 0 < h) (hsmall : |h| < C.radius)
    (hD : ∀ z : Space (n + 2), correctedParametricPullback p hp ell theta C D h hh.ne' hsmall z =
      (kappa p * (fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z)).det *
          phaseRadius p hp (flattenInverse p (z 1 / h)) ^ (p - 1))⁻¹)
    (y : Space (n + 2)) (hyU : correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y ∈ U)
    (hyQ : profileCutoffRadius p < ‖correctedParametricPullback p hp ell theta C
      (normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)) h hh.ne' hsmall y‖) :
    actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
      (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) =ᶠ[nhds y]
      fun z => h ^ (M + 1) * correctedParametricPullback p hp ell theta C (fun w => D w * R w) h hh.ne' hsmall z := by
  have hX := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hQ : ContDiff ℝ ∞ (normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)) :=
    normalizedGradientFamily_contDiff 0 1 ell theta _ C.ell_smooth C.theta_smooth (finiteProfileFamily_contDiff p hp v hv M)
  have hQpull := correctedParametricPullback_contDiff p hp ell theta C _ hQ h hh.ne' hsmall
  have hWU : IsOpen {z | correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z ∈ U} :=
    hU.preimage hX.continuous
  have hWQ : IsOpen {z | profileCutoffRadius p < ‖correctedParametricPullback p hp ell theta C
      (normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)) h hh.ne' hsmall z‖} :=
    isOpen_lt continuous_const hQpull.continuous.norm
  filter_upwards [hWU.mem_nhds hyU, hWQ.mem_nhds hyQ] with z hzU hzQ
  have hQne := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (profileCutoffRadius_pos p) hzQ))
  rw [actual_transformedResidual_identity p hp ell theta C v hv M c hc h hh hsmall z hQne]
  rw [hfactor _ hzU _ h hzQ, div_eq_mul_inv, ← hD z]
  change h ^ (M + 1) * R _ * correctedParametricPullback p hp ell theta C D h hh.ne' hsmall z =
    h ^ (M + 1) * (correctedParametricPullback p hp ell theta C D h hh.ne' hsmall z * R _)
  ring

theorem exists_transformedResidual_bounds_of_actual_factorization (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (U : Set (Space (n + 2))) (hU : IsOpen U)
    (R : (Space (n + 2) × ℝ) × ℝ → ℝ) (hR : ContDiff ℝ ∞ R) (hRp : IsFastPeriodicFamily (profilePeriod p) R)
    (hfactor : ∀ x ∈ U, ∀ s h : ℝ,
      profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h)‖ →
        independentApproximationResidual p h 0 1 c (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
          (profileFamilyAt (finiteProfileFamily p hp v M) h) (x, s) = h ^ (M + 1) * R ((x, s), h))
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hAvg : MapsTo (euclideanAverageInverseCLM n p) K U) :
    ∃ (A : (Space (n + 2) × ℝ) × ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ ε < C.radius ∧ ContDiff ℝ ∞ A ∧ IsFastPeriodicFamily (profilePeriod p) A ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
          (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) =ᶠ[nhds y]
          fun z => h ^ (M + 1) * correctedParametricPullback p hp ell theta C A h hh.ne' hsmall z) ∧
      ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
              (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall)) y| ≤ B * h ^ (M + 1) := by
  obtain ⟨D, δ, hδ, hδR, hδ1, hD, hDp, hDen⟩ := exists_smooth_residualDenominator_family p hp ell theta C
  let A : (Space (n + 2) × ℝ) × ℝ → ℝ := fun z => D z * R z
  have hA : ContDiff ℝ ∞ A := hD.mul hR
  have hAp : IsFastPeriodicFamily (profilePeriod p) A := fastPeriodicFamily_mul _ _ _ hDp hRp
  obtain ⟨η, hη, hηR, hnonzero⟩ := pulled_normalizedGradient_uniform_nonvanishing n p hp ell theta C v hv hvp M K hK
  obtain ⟨ζ, hζ, hζR, hbound⟩ := inverseComposedParametric_uniform_scaled_derivatives n p hp ell theta C A hA hAp K hK
  obtain ⟨ξ, hξ, hξR, hdomains⟩ := correctedFlatten_fixed_domains n p hp ell theta C hellc hthetac
    (∅ : Set (Space (n + 2))) K univ U isCompact_empty hK isOpen_univ hU (by simp [MapsTo]) hAvg
  let ε : ℝ := min δ (min η (min ζ ξ))
  have hε : 0 < ε := lt_min hδ (lt_min hη (lt_min hζ hξ))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεζ : ε ≤ ζ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεξ : ε ≤ ξ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlocal (h : ℝ) (hh : 0 < h) (hhε : h < ε) (hsmall : |h| < C.radius) (y : Space (n + 2)) (hy : y ∈ K) :
      actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
        (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) =ᶠ[nhds y]
        fun z => h ^ (M + 1) * correctedParametricPullback p hp ell theta C A h hh.ne' hsmall z := by
    exact actual_transformedResidual_eventuallyEq_factoredFamily p hp ell theta C v hv M c hc U hU R D hfactor h hh hsmall
      (hDen h hh (hhε.le.trans hεδ) hsmall) y
      (((hdomains h hh (lt_of_lt_of_le hhε hεξ)).2.2 hsmall).1 hy)
      (hnonzero h hh (lt_of_lt_of_le hhε hεη) hsmall y hy)
  refine ⟨A, ε, hε, hεδ.trans_lt hδR, hA, hAp, hlocal, fun r => ?_⟩
  obtain ⟨B, hB, hBr⟩ := hbound r
  refine ⟨B, hB, fun h hh hhε hsmall k hk is y hy => ?_⟩
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y (hlocal h hh hhε hsmall y hy)).eq_of_nhds
  rw [hloc, iteratedCoordinateDerivative_const_mul (List.ofFn is) (h ^ (M + 1)) _
    (correctedParametricPullback_contDiff p hp ell theta C A hA h hh.ne' hsmall)]
  have hb : |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
      (correctedParametricPullback p hp ell theta C A h hh.ne' hsmall) y| ≤ B :=
    hBr h hh (hhε.le.trans hεζ) hsmall k hk is y hy
  calc
    _ = h ^ (M + 1) * |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
        (correctedParametricPullback p hp ell theta C A h hh.ne' hsmall) y| := by
      rw [show h ^ k * (h ^ (M + 1) * iteratedCoordinateDerivative (List.ofFn is)
          (correctedParametricPullback p hp ell theta C A h hh.ne' hsmall) y) =
        h ^ (M + 1) * (h ^ k * iteratedCoordinateDerivative (List.ofFn is)
          (correctedParametricPullback p hp ell theta C A h hh.ne' hsmall) y) by ring,
        abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
    _ ≤ h ^ (M + 1) * B := mul_le_mul_of_nonneg_left hb (pow_nonneg hh.le _)
    _ = B * h ^ (M + 1) := mul_comm _ _

end

end WeightedCalderon.Profile
