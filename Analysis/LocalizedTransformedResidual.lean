module

public import FiniteTransformedResidual

/-!
# A genuine global smooth compact forcing representative for the fixed point

After a fixed smooth compact cutoff, the actual nonlinear residual equals
h^(M+1) times a global smooth fast-periodic family in the target variables.
Every scaled derivative is bounded on the entire space. This supplies
actual smooth compact forcing for whole-space Sobolev dilation.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem iteratedCoordinateDerivative_zero_function (w : List (Fin (n + 2))) :
    iteratedCoordinateDerivative w (fun _ : Space (n + 2) => (0 : ℝ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [iteratedCoordinateDerivative, ih]
    funext x
    simp [coordinateDerivative]

theorem exists_localized_actual_finite_transformedResidual (p : ℝ) (hp : 1 < p)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (Ksource Ktarget : Set (Space (n + 2))) (hKs : IsCompact Ksource) (hKt : IsCompact Ktarget)
    (hAvg : MapsTo (euclideanAverageInverseCLM n p) Ktarget Ksource) (M : ℕ)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχK : tsupport χ ⊆ Ktarget) :
    ∃ d : SmoothProfileCoefficients (Fin (n + 2)) (profilePeriod p),
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      ∃ (C : SlowCoordinateControl 0 1 ell theta)
        (B : (Space (n + 2) × ℝ) × ℝ → ℝ) (ε : ℝ),
        0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ContDiff ℝ ∞ B ∧ IsFastPeriodicFamily (flattenFastPeriod p) B ∧
        (∀ y ∉ tsupport χ, ∀ s h : ℝ, B ((y, s), h) = 0) ∧
        (∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
          (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
            (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y) =
            fun y => h ^ (M + 1) * phaseFamilyPullback 1 (fun _ => 0) B h y) ∧
        (∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
          ContDiff ℝ ∞ (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
            (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y) ∧
          HasCompactSupport (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
            (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y)) ∧
        ∀ r : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
          ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y : Space (n + 2),
            |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
              (fun z => χ z * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
                (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) z) y| ≤ D * h ^ (M + 1) := by
  obtain ⟨d, C, A, ε0, hε0, hε0R, hA, hAp, hlocal, hbounds⟩ :=
    exists_actual_finite_transformedResidual p hp c hc Ksource Ktarget hKs hKt hAvg M
  let ell := finiteAmplitudeFamily d.ell M
  let theta := finiteAmplitudeFamily d.theta M
  let ε : ℝ := min (ε0 / 2) 1
  have hε : 0 < ε := lt_min (half_pos hε0) zero_lt_one
  have hεε0 : ε < ε0 := (min_le_left _ _).trans_lt (half_lt_self hε0)
  have hεR : ε < C.radius := hεε0.trans hε0R
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C ε hεR Ktarget hKt
  let Φ := inverseComposedParametricFamily n p R A
  have hΦ : ContDiff ℝ ∞ Φ := inverseComposedParametricFamily_contDiff n p R A hR hA
  have hΦp : IsFastPeriodicFamily (flattenFastPeriod p) Φ := inverseComposedParametricFamily_periodic n p hp R A hRp hAp
  let B : (Space (n + 2) × ℝ) × ℝ → ℝ := fun z => χ z.1.1 * Φ z
  have hB : ContDiff ℝ ∞ B := (hχ.comp contDiff_fst.fst).mul hΦ
  have hBp : IsFastPeriodicFamily (flattenFastPeriod p) B :=
    fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) hΦp
  have hglobal (h : ℝ) (hh : 0 < h) (hhε : h ≤ ε) (hsmall : |h| < C.radius) :
      (fun y => χ y * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
        (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) y) =
        fun y => h ^ (M + 1) * phaseFamilyPullback 1 (fun _ => 0) B h y := by
    funext y
    by_cases hχ0 : χ y = 0
    · simp only [phaseFamilyPullback, B, hχ0, zero_mul, mul_zero]
    · have hy : y ∈ Ktarget := hχK (subset_tsupport χ hχ0)
      have hn := (hlocal h hh (hhε.trans_lt hεε0) hsmall y hy).eq_of_nhds
      have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
      have hΦeq := (inverseComposedParametricFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
        R V hV hReq A y hyV).eq_of_nhds
      rw [hn]
      unfold correctedParametricPullback
      rw [hΦeq]
      change χ y * (h ^ (M + 1) * phaseFamilyPullback 1 (fun _ => 0) Φ h y) =
        h ^ (M + 1) * (χ y * phaseFamilyPullback 1 (fun _ => 0) Φ h y)
      ring
  refine ⟨d, C, B, ε, hε, hεR, hε1, hB, hBp, ?_, hglobal, ?_, fun r => ?_⟩
  · intro y hy s h
    change χ y * Φ ((y, s), h) = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro h hh hhε hsmall
    refine ⟨?_, hχc.mul_right⟩
    rw [hglobal h hh hhε hsmall]
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n + 2) => h ^ (M + 1))).mul
      (phaseFamilyPullback_contDiff 1 (fun _ => 0) B contDiff_const hB h)
  · obtain ⟨D, hD, hbound⟩ := iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) B
      contDiff_const hB (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hBp (tsupport χ) hχc r
    refine ⟨D, hD, fun h hh hhε hsmall k hk is y => ?_⟩
    by_cases hy : y ∈ tsupport χ
    · rw [hglobal h hh hhε hsmall, iteratedCoordinateDerivative_const_mul (List.ofFn is) (h ^ (M + 1)) _
        (phaseFamilyPullback_contDiff 1 (fun _ => 0) B contDiff_const hB h)]
      have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback 1 (fun _ => 0) B
        contDiff_const hB h hh.ne' (List.ofFn is) y
      simp only [List.length_ofFn] at hcalc
      have hb : |phaseFamilyPullback 1 (fun _ => 0) (iteratedPhaseOperator 1 (fun _ => 0) B (List.ofFn is)) h y| ≤ D :=
        hbound k hk is y hy _ h (by rw [abs_of_pos hh]; exact hhε.trans hε1)
      calc
        _ = h ^ (M + 1) * |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (phaseFamilyPullback 1 (fun _ => 0) B h) y| := by
          rw [show h ^ k * (h ^ (M + 1) * iteratedCoordinateDerivative (List.ofFn is)
              (phaseFamilyPullback 1 (fun _ => 0) B h) y) =
            h ^ (M + 1) * (h ^ k * iteratedCoordinateDerivative (List.ofFn is)
              (phaseFamilyPullback 1 (fun _ => 0) B h) y) by ring,
            abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
        _ = h ^ (M + 1) * |phaseFamilyPullback 1 (fun _ => 0)
            (iteratedPhaseOperator 1 (fun _ => 0) B (List.ofFn is)) h y| := by rw [hcalc]
        _ ≤ h ^ (M + 1) * D := mul_le_mul_of_nonneg_left hb (pow_nonneg hh.le _)
        _ = D * h ^ (M + 1) := mul_comm _ _
    · have hz : (fun z => χ z * actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
          (actualRelativeAmplitude n p hp ell theta C d.corrector M h hh.ne' hsmall) z) =ᶠ[nhds y]
          fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      rw [(iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y hz).eq_of_nhds,
        iteratedCoordinateDerivative_zero_function]
      simpa only [mul_zero, abs_zero] using mul_nonneg hD (pow_nonneg hh.le (M + 1))

end

end WeightedCalderon.Profile
