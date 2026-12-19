module

public import FiniteApproximation

/-!
# Actual smooth remainder and noncriticality of every finite approximation

The all-order remainder is the integral Taylor remainder of the actual
constructed residual. Uniform noncriticality follows on a compact slow
set and the entire fast axis. The smooth regularization is then removed
by genuine local equality with the source flux.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem normalizedGradientFamily_periodic (a b : ι) (T : ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hWp : IsFastPeriodicFamily T W) :
    IsFastPeriodicFamily T (normalizedGradientFamily a b ell theta W) := by
  intro h
  exact normalizedApproximationGradient_periodic h T a b (amplitudeFamilyAt ell h)
    (amplitudeFamilyAt theta h) (profileFamilyAt W h) (hWp h)

theorem normalizedGradientFamily_uniform_nonvanishing (p : ℝ) (hp : 1 < p)
    (a b : ι) (hab : a ≠ b) (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (hWp : IsFastPeriodicFamily (profilePeriod p) W) (hW0 : profileFamilyAt W 0 = leadingProfile p hp) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ s h : ℝ, |h| < ε →
      profileCutoffRadius p < ‖normalizedGradientFamily a b ell theta W ((x, s), h)‖ := by
  apply PeriodicBounds.exists_uniform_nonvanishing K hK (profilePeriod p) (profilePeriod_pos p hp)
    (normalizedGradientFamily a b ell theta W)
    (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW).continuous
    (fun h x hx => normalizedGradientFamily_periodic a b (profilePeriod p) ell theta W hWp h x)
    (profileCutoffRadius p) (profileCutoffRadius_pos p)
  intro x hx s
  rw [normalizedGradientFamily_zero_of_leading p hp a b ell theta W hW0,
    euclideanWaveVector_norm p hp a b hab]
  have hr := phaseRadius_lower_bound p hp s
  unfold profileCutoffRadius
  linarith

theorem residualFamily_factorization_of_cancellation
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hJ : ContDiff ℝ ∞ J)
    (p : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (T : ℝ) (hWp : IsFastPeriodicFamily T W) (U : Set (EuclideanSpace ℝ ι)) (M : ℕ)
    (hcancel : ∀ k ≤ M, ∀ x ∈ U, ∀ s,
      residualCoefficient J p a b logWeight ell theta W k (x, s) = 0) :
    ∃ R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ,
      ContDiff ℝ ∞ R ∧ IsFastPeriodicFamily T R ∧ ∀ x ∈ U, ∀ s h : ℝ,
        residualFamily J p a b logWeight ell theta W ((x, s), h) = h ^ (M + 1) * R ((x, s), h) := by
  let P := residualFamily J p a b logWeight ell theta W
  have hP : ContDiff ℝ ∞ P := residualFamily_contDiff J hJ p a b logWeight ell theta W hlog hell htheta hW
  refine ⟨Approximation.iteratedDivide P (M + 1), Approximation.iteratedDivide_contDiff P hP (M + 1),
    iteratedDivide_fastPeriodic P hP T (residualFamily_periodic J p T a b logWeight ell theta W hWp) (M + 1), ?_⟩
  intro x hx s h
  have hsum : (∑ j ∈ Finset.range (M + 1), h ^ j • Approximation.smoothCoefficient P j (x, s)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hc : Approximation.smoothCoefficient P j (x, s) = 0 := hcancel j (by
      have h := Finset.mem_range.mp hj
      omega) x hx s
    rw [hc, smul_zero]
  have heq := Approximation.smooth_taylor_expansion P hP (M + 1) (x, s) h
  rw [hsum, zero_add] at heq
  exact heq

theorem exists_actual_finite_approximation
    (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (hlog : ContDiff ℝ ∞ logWeight)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients ι (profilePeriod p)) (U : Set (EuclideanSpace ℝ ι))
      (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ ContDiff ℝ ∞ R ∧ IsFastPeriodicFamily (profilePeriod p) R ∧
      IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ K, ∀ s h : ℝ, |h| < ε →
        profileCutoffRadius p < ‖normalizedGradientFamily a b
          (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)
          (finiteProfileFamily p hp d.corrector M) ((x, s), h)‖) ∧
      ∀ x ∈ U, ∀ s h : ℝ,
        profileCutoffRadius p < ‖normalizedGradientFamily a b
          (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)
          (finiteProfileFamily p hp d.corrector M) ((x, s), h)‖ →
        independentApproximationResidual p h a b logWeight
          (amplitudeFamilyAt (finiteAmplitudeFamily d.ell M) h)
          (amplitudeFamilyAt (finiteAmplitudeFamily d.theta M) h)
          (profileFamilyAt (finiteProfileFamily p hp d.corrector M) h) (x, s) =
            h ^ (M + 1) * R ((x, s), h) := by
  obtain ⟨J, hJ, hvalue, hJq, hDJq⟩ := exists_smooth_profileFlux_regularization p hp a b hab
  obtain ⟨d, U, hU, hKU, hcancel⟩ := exists_finite_residual_cancellation J hJ p hp a b hab hJq hDJq
    logWeight hlog K hK M
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  let W := finiteProfileFamily p hp d.corrector M
  have hell : ContDiff ℝ ∞ ell := finiteAmplitudeFamily_contDiff d.ell d.ell_smooth M
  have htheta : ContDiff ℝ ∞ theta := finiteAmplitudeFamily_contDiff d.theta d.theta_smooth M
  have hW : ContDiff ℝ ∞ W := finiteProfileFamily_contDiff p hp d.corrector d.corrector_smooth M
  have hWp : IsFastPeriodicFamily (profilePeriod p) W :=
    finiteProfileFamily_periodic p hp d.corrector d.corrector_periodic M
  obtain ⟨R, hR, hRp, hfactor⟩ := residualFamily_factorization_of_cancellation J hJ p a b logWeight
    ell theta W hlog hell htheta hW (profilePeriod p) hWp U M hcancel
  obtain ⟨ε, hε, hnonzero⟩ := normalizedGradientFamily_uniform_nonvanishing p hp a b hab K hK
    ell theta W hell htheta hW hWp (finiteProfileFamily_at_zero p hp d.corrector M)
  refine ⟨d, U, R, ε, hε, hR, hRp, hU, hKU, hnonzero, ?_⟩
  intro x hx s h hn
  have heh : ContDiff ℝ ∞ (amplitudeFamilyAt ell h) := by
    convert! hell.comp (contDiff_id.prodMk contDiff_const) using 1
  have hth : ContDiff ℝ ∞ (amplitudeFamilyAt theta h) := by
    convert! htheta.comp (contDiff_id.prodMk contDiff_const) using 1
  have hWh : ContDiff ℝ ∞ (profileFamilyAt W h) := by
    convert! hW.comp (contDiff_id.prodMk contDiff_const) using 1
  have heq := independentNonlinearOperator_regularization_eq J hJ p (profileCutoffRadius p)
    (profileCutoffRadius_pos p) hvalue h a b logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
    (profileFamilyAt W h) heh hth hWh (x, s) hn
  calc
    _ = residualFamily J p a b logWeight ell theta W ((x, s), h) := heq.symm
    _ = _ := hfactor x hx s h

end

end WeightedCalderon.Profile
