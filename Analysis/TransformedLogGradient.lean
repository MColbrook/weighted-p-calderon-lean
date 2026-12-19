module

public import InverseSlowComposition
public import ParametricCompositionBounds

/-!
# The actual transformed logarithmic weight has a smooth gradient factor

The factor is constructed from the true smooth inverse and an integral
FTC quotient.  It represents the actual unscaled gradient of b∘F_h⁻¹
locally and has bounded derivatives of every semiclassical order.  Thus
h∇log γ̃ = h times an actual bounded coefficient family.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def slowGradientFactorFamily (b : ι) (base : EuclideanSpace ℝ ι → ℝ)
    (Q : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (i : ι)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  coordinateDerivative i base z.1.1 + scaledPhaseOperator b (fun _ => 0) Q i z

theorem slowGradientFactorFamily_contDiff (b : ι) (base : EuclideanSpace ℝ ι → ℝ)
    (Q : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hbase : ContDiff ℝ ∞ base)
    (hQ : ContDiff ℝ ∞ Q) (i : ι) :
    ContDiff ℝ ∞ (slowGradientFactorFamily b base Q i) :=
  ((coordinateDerivative_contDiff i base hbase).comp contDiff_fst.fst).add
    (scaledPhaseOperator_contDiff b (fun _ => 0) Q contDiff_const hQ i)

theorem slowGradientFactorFamily_periodic (b : ι) (base : EuclideanSpace ℝ ι → ℝ)
    (Q : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (T : ℝ) (hQp : IsFastPeriodicFamily T Q) (i : ι) :
    IsFastPeriodicFamily T (slowGradientFactorFamily b base Q i) := by
  intro h y s
  change coordinateDerivative i base y + scaledPhaseOperator b (fun _ => 0) Q i ((y, s + T), h) = _
  have hOp := scaledPhaseOperator_periodic b (fun _ => 0) Q hQ T hQp i h y s
  change scaledPhaseOperator b (fun _ => 0) Q i ((y, s + T), h) =
    scaledPhaseOperator b (fun _ => 0) Q i ((y, s), h) at hOp
  rw [hOp]
  rfl

theorem coordinateDerivative_eq_slowGradientFactor_of_eventuallyEq (b : ι)
    (base : EuclideanSpace ℝ ι → ℝ) (hbase : ContDiff ℝ ∞ base)
    (Q : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (f : EuclideanSpace ℝ ι → ℝ) (h : ℝ) (hh : h ≠ 0)
    (y : EuclideanSpace ℝ ι) (i : ι)
    (heq : f =ᶠ[nhds y] fun x => base x + h * phaseFamilyPullback b (fun _ => 0) Q h x) :
    coordinateDerivative i f y =
      phaseFamilyPullback b (fun _ => 0) (slowGradientFactorFamily b base Q i) h y := by
  have hcalc := scaled_derivative_of_local_base_plus_remainder b base hbase Q hQ f h hh y [i] heq
  simp only [List.length_cons, List.length_nil, Nat.zero_add, pow_one,
    iteratedCoordinateDerivative, iteratedPhaseOperator] at hcalc
  apply mul_left_cancel₀ hh
  rw [hcalc]
  simp only [phaseFamilyPullback, slowGradientFactorFamily]
  ring

theorem exists_actual_transformedLogGradient_family (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (c : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ (G : Fin (n + 2) → (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ δ < C.radius ∧ (∀ i, ContDiff ℝ ∞ (G i)) ∧
      (∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ i, ∀ y ∈ K,
          coordinateDerivative i
            (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x)) =ᶠ[nhds y]
            phaseFamilyPullback 1 (fun _ => 0) (G i) h) ∧
      (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ →
        ∀ hsmall : |h| < C.radius, ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2),
        ∀ i, ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (coordinateDerivative i (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x))) y| ≤ B) := by
  classical
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let A := inverseComposedSlowFamily n p R c
  let Q := Approximation.smoothDivide A
  let base : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun y => c (euclideanAverageInverseCLM n p y)
  let G := slowGradientFactorFamily 1 base Q
  have hA : ContDiff ℝ ∞ A := inverseComposedSlowFamily_contDiff n p R c hR hc
  have hQ : ContDiff ℝ ∞ Q := Approximation.smoothDivide_contDiff A hA
  have hAp : IsFastPeriodicFamily (flattenFastPeriod p) A := inverseComposedSlowFamily_periodic n p hp R c hRp
  have hQp : IsFastPeriodicFamily (flattenFastPeriod p) Q := smoothDivide_fastPeriodic A hA _ hAp
  have hbase : ContDiff ℝ ∞ base := hc.comp (euclideanAverageInverseCLM n p).contDiff
  have hG (i) : ContDiff ℝ ∞ (G i) := slowGradientFactorFamily_contDiff 1 base Q hbase hQ i
  have hGp (i) : IsFastPeriodicFamily (flattenFastPeriod p) (G i) :=
    slowGradientFactorFamily_periodic 1 base Q hQ _ hQp i
  have hlocal (h : ℝ) (hh : 0 < h) (hhδ : h ≤ δ) (hsmall : |h| < C.radius)
      (i) (y : EuclideanSpace ℝ (Fin (n + 2))) (hy : y ∈ K) :
      coordinateDerivative i (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x)) =ᶠ[nhds y]
        phaseFamilyPullback 1 (fun _ => 0) (G i) h := by
    have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
    have hW : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) | (x, h) ∈ V} :=
      hV.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hW.mem_nhds hyV] with x hx
    have hlocal := inverseComposedPeriodicFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
      R V hV hEq (fun z => c z.1) x hx
    have hfactor : (fun z => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z)) =ᶠ[nhds x]
        fun z => base z + h * phaseFamilyPullback 1 (fun _ => 0) Q h z := by
      filter_upwards [hlocal] with z hz
      rw [hz]
      exact inverseComposedSlowFamily_factor n p R c hR hc z _ h
    exact coordinateDerivative_eq_slowGradientFactor_of_eventuallyEq 1 base hbase Q hQ _ h hh.ne' x i hfactor
  refine ⟨G, δ, hδ, hδR, hG, hGp, hlocal, fun r => ?_⟩
  have hexist (i : Fin (n + 2)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ k ≤ r, ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
        |iteratedPhaseOperator 1 (fun _ => 0) (G i) (List.ofFn is) ((y, s), h)| ≤ B :=
    iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) (G i) contDiff_const (hG i)
      (flattenFastPeriod p) (flattenFastPeriod_pos p hp) (hGp i) K hK r
  choose B hB hbound using hexist
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i hi => hB i), ?_⟩
  intro h hh hhδ hsmall k hk is i y hy
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ y
    (hlocal h hh hhδ hsmall i y hy)).eq_of_nhds
  rw [hloc]
  have hcalc := scaled_iterated_coordinateDerivative_phaseFamilyPullback 1 (fun _ => 0) (G i)
    contDiff_const (hG i) h hh.ne' (List.ofFn is) y
  simp only [List.length_ofFn] at hcalc
  rw [hcalc]
  exact (hbound i k hk is y hy _ h
    (by rw [abs_of_pos hh]; exact hhδ.trans (min_le_left _ _))).trans
    (Finset.single_le_sum (fun j hj => hB j) (Finset.mem_univ i))

end

end WeightedCalderon.Profile
