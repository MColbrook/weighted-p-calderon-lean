module

public import InverseParametricComposition

/-!
# Uniform scaled bounds for actual parameter-dependent periodic pullbacks

The estimates are proved for every actual coordinate derivative and use
the genuine joint smooth inverse family, not a separately assumed bound.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

theorem inverseComposedParametric_uniform_scaled_derivatives (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hAp : IsFastPeriodicFamily (profilePeriod p) A)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun x => A ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x,
              flattenInverse p (x 1 / h)), h)) y| ≤ B := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Bfamily := inverseComposedParametricFamily n p R A
  have hBfamily : ContDiff ℝ ∞ Bfamily := inverseComposedParametricFamily_contDiff n p R A hR hA
  have hBperiod : IsFastPeriodicFamily (flattenFastPeriod p) Bfamily :=
    inverseComposedParametricFamily_periodic n p hp R A hRp hAp
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  obtain ⟨B, hB, hbound⟩ := iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) Bfamily
    contDiff_const hBfamily (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hBperiod K hK r
  refine ⟨B, hB, fun h hh hhδ hsmall k hk is y hy => ?_⟩
  have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hhδ.trans (min_le_left _ _)
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
  have hlocal := inverseComposedParametricFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
    R V hV hEq A y hyV
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y hlocal).eq_of_nhds
  rw [hloc]
  have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback 1 (fun _ => 0) Bfamily
    contDiff_const hBfamily h hh.ne' (List.ofFn is) y
  simp only [List.length_ofFn] at hcalc
  rw [hcalc]
  exact hbound k hk is y hy _ h hh1

end

end WeightedCalderon.Profile
