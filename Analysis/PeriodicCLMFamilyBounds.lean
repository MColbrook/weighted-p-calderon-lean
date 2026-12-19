module

public import ParametricCompositionBounds

/-!
# Uniform actual scaled derivatives of pulled endomorphism families

A single smooth inverse localization is shared by all entries, so one
small h interval works for every derivative order and matrix component.
The finite constants are obtained from genuine periodic-family bounds.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

theorem pulled_endomorphism_uniform_scaled_bounds (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ →
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ContDiff ℝ ∞ A) (hAp : IsFastPeriodicFamily (profilePeriod p) A)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ i j : Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun x => A ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x,
              flattenInverse p (x 1 / h)), h) (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) y| ≤ B := by
  classical
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Φ : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ →
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := fun z =>
    A ((euclideanAverageInverseCLM n p z.1.1 + z.2 • R z, flattenInverse p z.1.2), z.2)
  have hslow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      euclideanAverageInverseCLM n p z.1.1 + z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add (contDiff_snd.smul hR)
  have hΦ : ContDiff ℝ ∞ Φ := by
    convert! hA.comp ((hslow.prodMk ((flattenInverse_contDiff p).comp contDiff_fst.snd)).prodMk contDiff_snd) using 1
  have hΦp : IsFastPeriodicFamily (flattenFastPeriod p) Φ := by
    intro h y s
    have hRvalue : R ((y, s + flattenFastPeriod p), h) = R ((y, s), h) := by convert! hRp h y s using 1
    change A ((euclideanAverageInverseCLM n p y + h • R ((y, s + flattenFastPeriod p), h),
      flattenInverse p (s + flattenFastPeriod p)), h) = _
    rw [hRvalue, flattenInverse_period_shift p hp]
    exact hAp _ _ _
  let Φij (i j : Fin (n + 2)) : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ :=
    fun z => Φ z (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i
  have hΦij (i j : Fin (n + 2)) : ContDiff ℝ ∞ (Φij i j) := by
    have hrow : ContDiff ℝ ∞ (fun z => Φ z (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j)) :=
      hΦ.clm_apply contDiff_const
    convert! (waveCoordinate i).contDiff.comp hrow using 1
    funext z
    simp [Φij]
  have hΦijp (i j : Fin (n + 2)) : IsFastPeriodicFamily (flattenFastPeriod p) (Φij i j) := by
    intro h y s
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) =>
      L (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) (hΦp h y s)
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  have hexist (i j : Fin (n + 2)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ k ≤ r, ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
        |iteratedPhaseOperator 1 (fun _ => 0) (Φij i j) (List.ofFn is) ((y, s), h)| ≤ B :=
    iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) (Φij i j) contDiff_const (hΦij i j)
      (flattenFastPeriod p) (flattenFastPeriod_pos p hp) (hΦijp i j) K hK r
  choose B hB hbound using hexist
  refine ⟨∑ i, ∑ j, B i j, Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => hB i j)), ?_⟩
  intro h hh hhδ hsmall k hk is i j y hy
  have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hhδ.trans (min_le_left _ _)
  have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
  have hW : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) | (x, h) ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  have hlocal : (fun x => A ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x,
      flattenInverse p (x 1 / h)), h) (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) =ᶠ[nhds y]
      phaseFamilyPullback 1 (fun _ => 0) (Φij i j) h := by
    filter_upwards [hW.mem_nhds hyV] with x hx
    have hinv := correctedFlattenInverse_decomposition n p hp ell theta C h hh.ne' hsmall x
    rw [← hEq (x, h) hx (x 1 / h)] at hinv
    simp only [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply,
      add_zero, Φij, Φ]
    rw [hinv]
  rw [(iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y hlocal).eq_of_nhds]
  have hscaled := scaled_iterated_coordinateDerivative_phaseFamilyPullback 1 (fun _ => 0) (Φij i j)
    contDiff_const (hΦij i j) h hh.ne' (List.ofFn is) y
  simp only [List.length_ofFn] at hscaled
  rw [hscaled]
  exact (hbound i j k hk is y hy _ h hh1).trans
    ((Finset.single_le_sum (fun a ha => hB i a) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a ha => Finset.sum_nonneg (fun b hb => hB a b)) (Finset.mem_univ i)))

end

end WeightedCalderon.Profile
