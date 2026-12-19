module

public import ActualTestedWave
public import ActualUniformHighInverse
public import TestDomainRestriction
public import NoncriticalConstructionDomains
public import OriginalWeightClassical
public import LocalizedResidualSobolev
public import WholeSobolevScaling

/-!
# Actual noncritical existence from the original local-weight data

This proves the main assertion of source Theorem 1.2 for every real p>1
and every dimension n+2, including two and p=2. The original weight is
smooth and positive only on its arbitrary open set. All compact logarithm,
fixed-domain geometry, finite ansatz, residual Sobolev graph, actual high
inverse, nonlinear estimates, fixed point and smooth bootstrap are
constructed. No inverse, solvability bridge or desired estimate is an input.
The conclusion includes the literal pointwise weighted p-Laplace equation.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000 in
theorem exists_smooth_noncritical_solution_near_compact
    (p : ℝ) (hp : 1 < p)
    (O : Set (Space (n + 2))) (hO : IsOpen O)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hKO : K ⊆ O)
    (γ : Space (n + 2) → ℝ) (hγ : ContDiffOn ℝ ∞ γ O)
    (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (W : TopologicalSpace.Opens (Space (n + 2))) (w : Space (n + 2) → ℝ),
      K ⊆ (W : Set (Space (n + 2))) ∧
      IsCompact (closure (W : Set (Space (n + 2)))) ∧
      closure (W : Set (Space (n + 2))) ⊆ O ∧
      ContDiffOn ℝ ∞ w (W : Set (Space (n + 2))) ∧
      (∀ x ∈ W, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ W, (∑ i : Fin (n + 2), PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      ∀ φ : SmoothTest W,
        (∫ x : Space (n + 2), ⟪flux p (γ x) (gradient w x),
          gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨c, U, V, hc, hcc, hcs, hKU, hUc, hUO, hmatch, hVc, hcoverage⟩ :=
    exists_original_weight_target_before_phases p hp O hO K hK hKO γ hγ hγpos
  obtain ⟨Ω, ψ, χ, Ksource, hVΩ, hΩc, hψΩ, hψone, hχ, hχc, hχrange, hχone, hKs, hAvg⟩ :=
    exists_fixed_nonlinear_construction_domains p V hVc
  let k := n + 4
  let M := n + 4
  obtain ⟨d, C, εF, heF, heFR, heF1, hforcing⟩ :=
    exists_localized_actual_finite_transformedResidual_sobolev p hp c hc
      Ksource (tsupport χ) hKs hχc hAvg M χ hχ hχc (Subset.refl _)
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  obtain ⟨D, hD, hF⟩ := hforcing k
  have hχΩ : ∀ x ∈ Ω, χ x = 1 := fun x hx => hχone x (subset_closure hx)
  obtain ⟨q, εI, CI, heI, heIR, heI1, hCI, R, hInverse⟩ :=
    exists_actual_uniform_high_inverse p hp ell theta C d.corrector d.corrector_smooth
      d.corrector_periodic M c χ hc hχ hχc (fun x => (hχrange x).1) hχΩ
      (closure (Ω : Set (Space (n + 2)))) hΩc subset_closure
      (SobolevSpace.Approximation.standardMollifier (n + 2)) k ψ hψΩ
  have hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by
    dsimp only [k]
    push_cast
    linarith
  have hm : 3 + (n + 2) / 2 ≤ k + 2 := by dsimp only [k]; omega
  let qexp : ℝ := ((M + 1 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) / 2
  have hqexp : 3 ≤ qexp := by
    dsimp only [qexp, M]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hχV : ∀ x ∈ V, χ x = 1 := fun x hx => hχΩ x (hVΩ (subset_closure hx))
  obtain ⟨εN, heN, heNR, heN1, hWave⟩ :=
    exists_actual_noncritical_wave_of_rescaled_inverse
      p hp ell theta C d.corrector d.corrector_smooth d.corrector_periodic M c χ hc hχ hχc
      (closure (V : Set (Space (n + 2)))) hVc subset_closure hχV hk hm CI D qexp hCI hD hqexp
  obtain ⟨εG, heG, heGR, heG1, hcover⟩ := hcoverage ell theta C
    (finiteAmplitudeFamily_compact_slow_support d.ell d.ell_compact M)
    (finiteAmplitudeFamily_compact_slow_support d.theta d.theta_compact M)
  let h := min εF (min εI (min εN εG))
  have hh : 0 < h := lt_min heF (lt_min heI (lt_min heN heG))
  have hhF : h ≤ εF := min_le_left _ _
  have hhI : h ≤ εI := (min_le_right _ _).trans (min_le_left _ _)
  have hhN : h ≤ εN := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhG : h ≤ εG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : |h| < C.radius := by rw [abs_of_pos hh]; exact hhI.trans_lt heIR
  obtain ⟨F, hFrows, hFbound⟩ := hF h hh hhF hs
  have hFbase : baseRepresentative F =ᵐ[volume]
      (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
        (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hs) y) := by
    simpa only [baseRepresentative, wkpBaseCoordinateCLM_apply, baseIndex_toList,
      iteratedCoordinateDerivative] using! hFrows (baseIndex (n + 2) k)
  have hFactual : ∀ᵐ y ∂volume, y ∈ V → baseRepresentative F y =
      actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hs
        (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hs) y := by
    filter_upwards [hFbase] with y hy hyv
    rw [hy, hχV y hyv, one_mul]
  have hFnorm : ‖dilationWkpCLM (by norm_num) h hh.ne' F‖ ≤ D * h ^ qexp :=
    norm_dilation_le_of_wholeScaled_bound hh F D M hFbound
  obtain ⟨hop, hRtest, Rhat, hRnorm, hRbase⟩ := hInverse h hh hhI
  have hopV := actualTransformedLinearized_model_identity_restrict
    (fun x hx => hVΩ (subset_closure hx)) p hp ell theta C d.corrector M c h hh.ne' hs
    (q h) (hop hs)
  let T : WholeHk (n + 2) k →L[ℝ] DerivLp (n + 2) 2 Set.univ :=
    nativeLocalizedL2Operator Ω.isOpen.measurableSet ψ (R h)
  have hT := nativeLocalizedL2Operator_perturbedModel_tested (k := k)
    (fun x hx => hVΩ (subset_closure hx)) ψ hψΩ (fun x hx => hψone x (subset_closure hx))
    p h 0 1 (flattenedModelCoefficient p) (flattenedModelCoefficient_contDiff p) (q h) (R h) hRtest
  obtain ⟨U0, u, hUnorm, hu, hurep, hw, hgradient, hne, hweak⟩ :=
    hWave h hh hhN hs T Rhat hRbase hRnorm (q h) hopV hT F hFactual hFnorm
  let a := fun y => actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hs y +
    amplitudeRescale h u y
  let w := actualComposedRelativeWave p hp ell theta h a
  let W := homeomorphPreimageTestDomain
    (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) V
  have hUW : (U : Set (Space (n + 2))) ⊆ (W : Set (Space (n + 2))) :=
    subset_closure.trans (hcover h hh hhG hs)
  obtain ⟨hwU, hneU, hstrongU, hweakU⟩ := classical_noncritical_original_weight_restrict p U W hUW
    c γ w (hγ.mono (subset_closure.trans hUO))
    (fun x hx => hmatch x (subset_closure hx)) hw hne hweak
  exact ⟨U, w, hKU, hUc, hUO, hwU, hneU, hstrongU, hweakU⟩


end WeightedCalderon.Nonlinear
