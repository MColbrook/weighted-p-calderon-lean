module

public import CorrectedInverseFamily
public import SlowInverseEstimates
public import ScaledPhaseBounds

/-!
# Actual all-order scaled bounds for the corrected inverse

The actual inverse is locally a fixed linear map plus h times a proved
globally smooth periodic family. Every derivative and cutoff equality
below is an actual Frechet derivative or equality near the target point.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem iteratedCoordinateDerivative_clm_constant (L : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (is : List ι) (his : is ≠ []) :
    ∃ c : ℝ, |c| ≤ ‖L‖ ∧ iteratedCoordinateDerivative is L = fun _ => c := by
  induction is with
  | nil => exact False.elim (his rfl)
  | cons j is ih =>
    cases is with
    | nil =>
      refine ⟨L (EuclideanSpace.basisFun ι ℝ j), ?_, ?_⟩
      · simpa [Real.norm_eq_abs] using L.le_opNorm (EuclideanSpace.basisFun ι ℝ j)
      · funext x
        change fderiv ℝ L x (EuclideanSpace.basisFun ι ℝ j) = _
        rw [L.hasFDerivAt.fderiv]
    | cons k ks =>
      obtain ⟨c, hc, hfun⟩ := ih (by simp)
      refine ⟨0, by simpa using norm_nonneg L, ?_⟩
      change coordinateDerivative j (iteratedCoordinateDerivative (k :: ks) L) = _
      rw [hfun]
      funext x
      simp [coordinateDerivative]

theorem scaled_derivative_of_local_linear_plus_remainder (b : ι)
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hR : ContDiff ℝ ∞ R) (f : EuclideanSpace ℝ ι → ℝ)
    (h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ ι) (is : List ι)
    (heq : f =ᶠ[nhds x] fun y => L y + h * phaseFamilyPullback b (fun _ => 0) R h y) :
    h ^ is.length * iteratedCoordinateDerivative is f x =
      h ^ is.length * iteratedCoordinateDerivative is L x +
      h * phaseFamilyPullback b (fun _ => 0) (iteratedPhaseOperator b (fun _ => 0) R is) h x := by
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq is _ _ x heq).eq_of_nhds
  rw [hloc, iteratedCoordinateDerivative_add_const_mul is L _ L.contDiff
    (phaseFamilyPullback_contDiff b (fun _ => 0) R contDiff_const hR h) h]
  calc
    _ = h ^ is.length * iteratedCoordinateDerivative is L x +
        h * (h ^ is.length * iteratedCoordinateDerivative is (phaseFamilyPullback b (fun _ => 0) R h) x) := by ring
    _ = _ := by rw [scaled_iterated_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) R contDiff_const hR h hh is x]

theorem correctedFlattenInverse_component_eventuallyEq (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (V : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)) (hV : IsOpen V)
    (hEq : ∀ z ∈ V, ∀ s : ℝ, R ((z.1, s), z.2) = correctedInverseRemainderFamily n p hp ell theta C (z, s))
    (y : EuclideanSpace ℝ (Fin (n + 2))) (hy : (y, h) ∈ V) (i : Fin (n + 2)) :
    (fun x => correctedFlattenInverse n p hp ell theta C h hh hsmall x i) =ᶠ[nhds y]
      fun x => ((waveCoordinate i).comp (euclideanAverageInverseCLM n p)) x +
        h * phaseFamilyPullback 1 (fun _ => 0) (fun z => R z i) h x := by
  have hW : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) | (x, h) ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  filter_upwards [hW.mem_nhds hy] with x hx
  have heq := correctedFlattenInverse_decomposition n p hp ell theta C h hh hsmall x
  rw [← hEq (x, h) hx (x 1 / h)] at heq
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z i) heq
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, phaseFamilyPullback,
    approximationPhase, amplitudeFamilyAt] using hi

theorem correctedFlattenInverse_uniform_scaled_derivatives (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ i : Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun x => correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x i) y| ≤ B * h := by
  classical
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Ri (i : Fin (n + 2)) : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ := fun z => R z i
  let L (i : Fin (n + 2)) := (waveCoordinate i).comp (euclideanAverageInverseCLM n p)
  have hRi (i : Fin (n + 2)) : ContDiff ℝ ∞ (Ri i) := by
    convert! (waveCoordinate i).contDiff.comp hR using 1
    funext z
    simp [Ri]
  have hRip (i : Fin (n + 2)) : IsFastPeriodicFamily (flattenFastPeriod p) (Ri i) := by
    intro h y s
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z i) (hRp h y s)
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  have hexist (i : Fin (n + 2)) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ k ≤ r, ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
      |iteratedPhaseOperator 1 (fun _ => 0) (Ri i) (List.ofFn is) ((y, s), h)| ≤ D :=
    iteratedPhaseOperator_uniform_bound_order 1 (fun _ => 0) (Ri i) contDiff_const (hRi i)
      (flattenFastPeriod p) (flattenFastPeriod_pos p hp) (hRip i) K hK r
  choose D hD hbound using hexist
  refine ⟨∑ i, (‖L i‖ + D i), Finset.sum_nonneg (fun i hi => add_nonneg (norm_nonneg _) (hD i)), ?_⟩
  intro h hh hhδ hsmall k hk0 hk is i y hy
  have hh1 : h ≤ 1 := hhδ.trans hδ1
  have habsh : |h| ≤ 1 := by rwa [abs_of_pos hh]
  have hTube : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
  have hlocal := correctedFlattenInverse_component_eventuallyEq n p hp ell theta C h hh.ne' hsmall R V hV hEq y hTube i
  have hcalc := scaled_derivative_of_local_linear_plus_remainder 1 (L i) (Ri i) (hRi i) _ h hh.ne' y (List.ofFn is) hlocal
  have hlist : List.ofFn is ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  obtain ⟨c, hc, hconstant⟩ := iteratedCoordinateDerivative_clm_constant (L i) (List.ofFn is) hlist
  rw [hconstant] at hcalc
  simp only [List.length_ofFn] at hcalc
  have hpow : h ^ k ≤ h := by
    have hkeq : k = (k - 1) + 1 := by omega
    rw [hkeq, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh1) hh.le).trans_eq (one_mul h)
  have hQ := hbound i k hk is y hy (approximationPhase h 1 (amplitudeFamilyAt (fun _ => 0) h) y) h habsh
  have hpart : |h ^ k * c| ≤ h * ‖L i‖ := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le _)]
    exact mul_le_mul hpow hc (abs_nonneg c) hh.le
  calc
    _ = |h ^ k * c + h * phaseFamilyPullback 1 (fun _ => 0)
        (iteratedPhaseOperator 1 (fun _ => 0) (Ri i) (List.ofFn is)) h y| := congrArg abs hcalc
    _ ≤ |h ^ k * c| + |h * phaseFamilyPullback 1 (fun _ => 0)
        (iteratedPhaseOperator 1 (fun _ => 0) (Ri i) (List.ofFn is)) h y| := abs_add_le _ _
    _ ≤ h * ‖L i‖ + h * D i := by
      have hrem : |h * phaseFamilyPullback 1 (fun _ => 0)
          (iteratedPhaseOperator 1 (fun _ => 0) (Ri i) (List.ofFn is)) h y| ≤ h * D i := by
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left hQ hh.le
      exact add_le_add hpart hrem
    _ = (‖L i‖ + D i) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j hj => add_nonneg (norm_nonneg _) (hD j)) (Finset.mem_univ i)) hh.le

end

end WeightedCalderon.Profile
