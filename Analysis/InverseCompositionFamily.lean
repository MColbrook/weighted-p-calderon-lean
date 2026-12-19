module

public import CorrectedInverseEstimates

/-!
# Actual transformed periodic coefficients and their scaled bounds

The fast phase is the proved inverse profile phase. A periodic coefficient
is composed with the actual corrected inverse near a compact target tube;
its independent-variable representation is globally smooth and periodic.
The resulting bounds concern the actual coordinate derivatives.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

def inverseComposedPeriodicFamily (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : ℝ :=
  c (euclideanAverageInverseCLM n p z.1.1 + z.2 • R z, flattenInverse p z.1.2)

theorem inverseComposedPeriodicFamily_contDiff (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hR : ContDiff ℝ ∞ R) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (inverseComposedPeriodicFamily n p R c) := by
  have hslow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      euclideanAverageInverseCLM n p z.1.1 + z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add
      (contDiff_snd.smul hR)
  convert! hc.comp (hslow.prodMk ((flattenInverse_contDiff p).comp contDiff_fst.snd)) using 1

theorem inverseComposedPeriodicFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (c : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hRp : IsFastPeriodicFamily (flattenFastPeriod p) R)
    (hcp : IsFastPeriodic (profilePeriod p) c) :
    IsFastPeriodicFamily (flattenFastPeriod p) (inverseComposedPeriodicFamily n p R c) := by
  intro h y s
  change c (euclideanAverageInverseCLM n p y + h • R ((y, s + flattenFastPeriod p), h),
      flattenInverse p (s + flattenFastPeriod p)) = _
  have hRvalue : R ((y, s + flattenFastPeriod p), h) = R ((y, s), h) := by
    convert! hRp h y s using 1
  rw [hRvalue, flattenInverse_period_shift p hp]
  exact hcp _ _

theorem inverseComposedPeriodicFamily_eventuallyEq (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (V : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)) (hV : IsOpen V)
    (hEq : ∀ z ∈ V, ∀ s : ℝ,
      R ((z.1, s), z.2) = correctedInverseRemainderFamily n p hp ell theta C (z, s))
    (c : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) (hy : (y, h) ∈ V) :
    (fun x => c (correctedFlattenInverse n p hp ell theta C h hh hsmall x,
        flattenInverse p (x 1 / h))) =ᶠ[nhds y]
      phaseFamilyPullback 1 (fun _ => 0) (inverseComposedPeriodicFamily n p R c) h := by
  have hW : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) | (x, h) ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  filter_upwards [hW.mem_nhds hy] with x hx
  have heq := correctedFlattenInverse_decomposition n p hp ell theta C h hh hsmall x
  rw [← hEq (x, h) hx (x 1 / h)] at heq
  simp only [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply,
    Pi.zero_apply, add_zero, inverseComposedPeriodicFamily]
  rw [heq]

theorem inverseComposedPeriodic_uniform_scaled_derivatives (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (c : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c) (hcp : IsFastPeriodic (profilePeriod p) c)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x,
              flattenInverse p (x 1 / h))) y| ≤ B := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let A := inverseComposedPeriodicFamily n p R c
  have hA : ContDiff ℝ ∞ A := inverseComposedPeriodicFamily_contDiff n p R c hR hc
  have hAp : IsFastPeriodicFamily (flattenFastPeriod p) A :=
    inverseComposedPeriodicFamily_periodic n p hp R c hRp hcp
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  obtain ⟨B, hB, hbound⟩ := iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) A
    contDiff_const hA (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hAp K hK r
  refine ⟨B, hB, fun h hh hhδ hsmall k hk is y hy => ?_⟩
  have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hhδ.trans (min_le_left _ _)
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
  have hlocal := inverseComposedPeriodicFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
    R V hV hEq c y hyV
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y hlocal).eq_of_nhds
  rw [hloc]
  have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback 1 (fun _ => 0) A
    contDiff_const hA h hh.ne' (List.ofFn is) y
  simp only [List.length_ofFn] at hcalc
  rw [hcalc]
  exact hbound k hk is y hy _ h hh1

end

end WeightedCalderon.Profile
