module

public import ScaledPhaseBounds

/-!
# Source Lemma 3.2: actual finite approximation and every scaled C bound

The compact slow coefficients are the literal finite polynomials (4.1).
`corrector j` denotes source v_(j+1). The residual uses the actual
Euclidean gradient, nonlinear flux and divergence, with the exact source
normalizing factors. Bounds hold for every fixed derivative order and
all p>1, including p=2, in every finite Euclidean dimension n≥2.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def physicalNormalizedGradient (h : ℝ) (a b : ι) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (W : EuclideanSpace ℝ ι × ℝ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (h * Real.exp (-approximationExponent h a ell x)) • gradient (approximationWave h a b ell theta W) x

theorem physicalNormalizedGradient_eq (h : ℝ) (hh : h ≠ 0) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (x : EuclideanSpace ℝ ι) :
    physicalNormalizedGradient h a b ell theta W x =
      normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x) := by
  classical
  unfold physicalNormalizedGradient
  rw [gradient_approximationWave h hh a b ell theta W x (hell.differentiable (by simp) x)
    (htheta.differentiable (by simp) x) (hW.differentiable (by simp) _), smul_smul]
  have hscalar : (h * Real.exp (-approximationExponent h a ell x)) *
      (Real.exp (approximationExponent h a ell x) / h) = 1 := by
    calc
      _ = Real.exp (-approximationExponent h a ell x) * Real.exp (approximationExponent h a ell x) := by
        field_simp [hh]
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [hscalar, one_smul]

theorem exists_finite_approximation_scaled_derivative_estimates
    (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (hlog : ContDiff ℝ ∞ logWeight)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients ι (profilePeriod p)) (ε : ℝ), 0 < ε ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p hp d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p < ‖physicalNormalizedGradient h a b (amplitudeFamilyAt ell h)
          (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε → ∀ k ≤ r,
        ∀ is : Fin k → ι, ∀ x ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (physicalNormalizedResidual p h a b logWeight (amplitudeFamilyAt ell h)
              (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x| ≤ C * h ^ (M + 1) := by
  obtain ⟨d, U, R, ε, hε, hR, hRp, hU, hKU, hn, hfactor⟩ :=
    exists_actual_finite_approximation p hp a b hab logWeight hlog K hK M
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  let W := finiteProfileFamily p hp d.corrector M
  have hell : ContDiff ℝ ∞ ell := finiteAmplitudeFamily_contDiff d.ell d.ell_smooth M
  have htheta : ContDiff ℝ ∞ theta := finiteAmplitudeFamily_contDiff d.theta d.theta_smooth M
  have hW : ContDiff ℝ ∞ W := finiteProfileFamily_contDiff p hp d.corrector d.corrector_smooth M
  have heh (h : ℝ) : ContDiff ℝ ∞ (amplitudeFamilyAt ell h) := by
    convert! hell.comp (contDiff_id.prodMk contDiff_const) using 1
  have hth (h : ℝ) : ContDiff ℝ ∞ (amplitudeFamilyAt theta h) := by
    convert! htheta.comp (contDiff_id.prodMk contDiff_const) using 1
  have hWh (h : ℝ) : ContDiff ℝ ∞ (profileFamilyAt W h) := by
    convert! hW.comp (contDiff_id.prodMk contDiff_const) using 1
  have hnorm (h : ℝ) (hh : 0 < h) (hsmall : h < min ε 1) (x : EuclideanSpace ℝ ι) (hx : x ∈ K) (s : ℝ) :
      profileCutoffRadius p < ‖normalizedGradientFamily a b ell theta W ((x, s), h)‖ := by
    exact hn x hx s h (by rw [abs_of_pos hh]; exact lt_of_lt_of_le hsmall (min_le_left _ _))
  refine ⟨d, min ε 1, lt_min hε (by norm_num), ?_, ?_⟩
  · intro h hh hsmall x hx
    rw [physicalNormalizedGradient_eq h hh.ne' a b _ _ _ (heh h) (hth h) (hWh h)]
    exact hnorm h hh hsmall x hx _
  · intro r
    obtain ⟨C, hC, hbound⟩ := iteratedPhaseOperator_uniform_bound_order b theta R htheta hR
      (profilePeriod p) (profilePeriod_pos p hp) hRp K hK r
    refine ⟨C, hC, ?_⟩
    intro h hh hsmall k hk is x hx
    have hlocal := physicalNormalizedResidual_eventuallyEq_remainder p h hh a b logWeight ell theta W R
      hlog hell htheta hW U hU x (hKU hx) M (profileCutoffRadius p) (profileCutoffRadius_pos p)
      (fun y hy s hygood => hfactor y hy s h hygood) (hnorm h hh hsmall x hx _)
    have hderiv := scaled_derivative_physicalNormalizedResidual p h hh a b logWeight ell theta W R htheta hR
      x M (List.ofFn is) hlocal
    have hpow : 0 ≤ h ^ (M + 1) := pow_nonneg hh.le _
    have hB := hbound k hk is x hx (approximationPhase h b (amplitudeFamilyAt theta h) x) h (by
      rw [abs_of_pos hh]
      exact (lt_of_lt_of_le hsmall (min_le_right _ _)).le)
    have habs := congrArg abs hderiv
    conv at habs =>
      rhs
      rw [abs_mul, abs_of_nonneg hpow]
    calc
      _ = h ^ (M + 1) * |iteratedPhaseOperator b theta R (List.ofFn is)
          ((x, approximationPhase h b (amplitudeFamilyAt theta h) x), h)| := by
        simpa only [List.length_ofFn, phaseFamilyPullback] using habs
      _ ≤ h ^ (M + 1) * C := mul_le_mul_of_nonneg_left hB hpow
      _ = _ := mul_comm _ _

/-- The source finite approximation conclusion, with the scaled C norm
written as a literal maximum of L-infinity coordinate partial bounds.
The stronger pointwise bounds for every ordered partial are proved above. -/
theorem exists_finite_approximation
    (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (hlog : ContDiff ℝ ∞ logWeight)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients ι (profilePeriod p)) (ε : ℝ), 0 < ε ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p hp d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p < ‖physicalNormalizedGradient h a b (amplitudeFamilyAt ell h)
          (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε →
        scaledCoordinateLInftyCNorm h r K
          (physicalNormalizedResidual p h a b logWeight (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h)) ≤ ENNReal.ofReal (C * h ^ (M + 1)) := by
  obtain ⟨d, ε, hε, hn, hderiv⟩ :=
    exists_finite_approximation_scaled_derivative_estimates p hp a b hab logWeight hlog K hK M
  refine ⟨d, ε, hε, hn, ?_⟩
  intro r
  obtain ⟨C, hC, hbound⟩ := hderiv r
  refine ⟨C, hC, ?_⟩
  intro h hh hsmall
  apply scaledCoordinateLInftyCNorm_le h r K hK.measurableSet _ (C * h ^ (M + 1))
    (mul_nonneg hC (pow_nonneg hh.le _))
  exact hbound h hh hsmall

end

end WeightedCalderon.Profile
