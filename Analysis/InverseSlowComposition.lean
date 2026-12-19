module

public import InverseCompositionFamily

/-!
# Actual transformed slow coefficients gain h in positive scaled order

An actual fundamental-theorem quotient separates the h-independent slow
coefficient from the oscillating correction. No asymptotic expansion or
derivative bound is assumed. The estimates hold for every fixed finite
order on every compact target set.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem iteratedCoordinateDerivative_uniform_bound_order
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ r, ∀ is : Fin k → ι, ∀ x ∈ K,
      |iteratedCoordinateDerivative (List.ofFn is) f x| ≤ B := by
  classical
  have hexist (w : Σ k : Fin (r + 1), Fin k.val → ι) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |iteratedCoordinateDerivative (List.ofFn w.2) f x| ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((iteratedCoordinateDerivative_contDiff (List.ofFn w.2) f hf).continuous.continuousOn)
    refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
    exact (hB x hx).trans (le_max_right _ _)
  choose B hB hbound using hexist
  refine ⟨∑ w, B w, Finset.sum_nonneg (fun w hw => hB w), fun k hk is x hx => ?_⟩
  let w : Σ k : Fin (r + 1), Fin k.val → ι := ⟨⟨k, by omega⟩, is⟩
  exact (hbound w x hx).trans (Finset.single_le_sum (fun v hv => hB v) (Finset.mem_univ w))

theorem scaled_derivative_of_local_base_plus_remainder (b : ι)
    (base : EuclideanSpace ℝ ι → ℝ) (hbase : ContDiff ℝ ∞ base)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hR : ContDiff ℝ ∞ R)
    (f : EuclideanSpace ℝ ι → ℝ) (h : ℝ) (hh : h ≠ 0)
    (x : EuclideanSpace ℝ ι) (is : List ι)
    (heq : f =ᶠ[nhds x] fun y => base y + h * phaseFamilyPullback b (fun _ => 0) R h y) :
    h ^ is.length * iteratedCoordinateDerivative is f x =
      h ^ is.length * iteratedCoordinateDerivative is base x +
      h * phaseFamilyPullback b (fun _ => 0) (iteratedPhaseOperator b (fun _ => 0) R is) h x := by
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq is _ _ x heq).eq_of_nhds
  rw [hloc, iteratedCoordinateDerivative_add_const_mul is base _ hbase
    (phaseFamilyPullback_contDiff b (fun _ => 0) R contDiff_const hR h) h]
  calc
    _ = h ^ is.length * iteratedCoordinateDerivative is base x +
        h * (h ^ is.length * iteratedCoordinateDerivative is (phaseFamilyPullback b (fun _ => 0) R h) x) := by ring
    _ = _ := by rw [scaled_iterated_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) R contDiff_const hR h hh is x]

def inverseComposedSlowFamily (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :
    (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ :=
  inverseComposedPeriodicFamily n p R (fun z => c z.1)

theorem inverseComposedSlowFamily_contDiff (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hR : ContDiff ℝ ∞ R) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (inverseComposedSlowFamily n p R c) :=
  inverseComposedPeriodicFamily_contDiff n p R _ hR (hc.comp contDiff_fst)

theorem inverseComposedSlowFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hRp : IsFastPeriodicFamily (flattenFastPeriod p) R) :
    IsFastPeriodicFamily (flattenFastPeriod p) (inverseComposedSlowFamily n p R c) :=
  inverseComposedPeriodicFamily_periodic n p hp R _ hRp (fun _ _ => rfl)

theorem inverseComposedSlowFamily_factor (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hR : ContDiff ℝ ∞ R) (hc : ContDiff ℝ ∞ c)
    (y : EuclideanSpace ℝ (Fin (n + 2))) (s h : ℝ) :
    inverseComposedSlowFamily n p R c ((y, s), h) =
      c (euclideanAverageInverseCLM n p y) +
        h * Approximation.smoothDivide (inverseComposedSlowFamily n p R c) ((y, s), h) := by
  have hfactor := Approximation.smoothDivide_factor _
    (inverseComposedSlowFamily_contDiff n p R c hR hc) (y, s) h
  have hzero : inverseComposedSlowFamily n p R c ((y, s), 0) = c (euclideanAverageInverseCLM n p y) := by
    simp [inverseComposedSlowFamily, inverseComposedPeriodicFamily]
  rw [hzero] at hfactor
  simpa only [smul_eq_mul] using (sub_eq_iff_eq_add.mp hfactor).trans (add_comm _ _)

theorem inverseComposedSlow_uniform_scaled_derivatives (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x)) y| ≤ B * h := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let A := inverseComposedSlowFamily n p R c
  let Q := Approximation.smoothDivide A
  let base : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun y => c (euclideanAverageInverseCLM n p y)
  have hA : ContDiff ℝ ∞ A := inverseComposedSlowFamily_contDiff n p R c hR hc
  have hQ : ContDiff ℝ ∞ Q := Approximation.smoothDivide_contDiff A hA
  have hAp : IsFastPeriodicFamily (flattenFastPeriod p) A := inverseComposedSlowFamily_periodic n p hp R c hRp
  have hQp : IsFastPeriodicFamily (flattenFastPeriod p) Q := smoothDivide_fastPeriodic A hA _ hAp
  have hbase : ContDiff ℝ ∞ base := hc.comp (euclideanAverageInverseCLM n p).contDiff
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  obtain ⟨D, hD, hfast⟩ := iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) Q
    contDiff_const hQ (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hQp K hK r
  obtain ⟨B, hB, hslow⟩ := iteratedCoordinateDerivative_uniform_bound_order base hbase K hK r
  refine ⟨B + D, add_nonneg hB hD, fun h hh hhδ hsmall k hk0 hk is y hy => ?_⟩
  have hh1 : h ≤ 1 := hhδ.trans (min_le_left _ _)
  have habsh : |h| ≤ 1 := by rwa [abs_of_pos hh]
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
  have hlocal := inverseComposedPeriodicFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
    R V hV hEq (fun z => c z.1) y hyV
  have hlocal' : (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x)) =ᶠ[nhds y]
      fun x => base x + h * phaseFamilyPullback 1 (fun _ => 0) Q h x := by
    filter_upwards [hlocal] with x hx
    change c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x) = _
    rw [hx]
    exact inverseComposedSlowFamily_factor n p R c hR hc x _ h
  have hcalc := scaled_derivative_of_local_base_plus_remainder 1 base hbase Q hQ _ h hh.ne' y (List.ofFn is) hlocal'
  simp only [List.length_ofFn] at hcalc
  have hpow : h ^ k ≤ h := by
    have hkeq : k = (k - 1) + 1 := by omega
    rw [hkeq, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh1) hh.le).trans_eq (one_mul h)
  have hbasebound : |h ^ k * iteratedCoordinateDerivative (List.ofFn is) base y| ≤ h * B := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
    exact mul_le_mul hpow (hslow k hk is y hy) (abs_nonneg _) hh.le
  have hrembound : |h * phaseFamilyPullback 1 (fun _ => 0)
      (iteratedPhaseOperator 1 (fun _ => 0) Q (List.ofFn is)) h y| ≤ h * D := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hfast k hk is y hy _ h habsh) hh.le
  calc
    _ = |h ^ k * iteratedCoordinateDerivative (List.ofFn is) base y +
        h * phaseFamilyPullback 1 (fun _ => 0) (iteratedPhaseOperator 1 (fun _ => 0) Q (List.ofFn is)) h y| := congrArg abs hcalc
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hbasebound hrembound)
    _ = (B + D) * h := by ring

end

end WeightedCalderon.Profile
