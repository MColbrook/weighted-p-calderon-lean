module

public import ScaledPhaseCalculus
public import FiniteApproximationBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Uniform all-order scaled bounds for the actual physical residual

All differentiations are actual coordinate Frechet derivatives. Local
equality with the smooth phase-substituted remainder suffices for every
derivative, including when the actual flux is singular at exterior points.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem iteratedPhaseOperator_uniform_bound (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (T : ℝ) (hT : 0 < T) (hRp : IsFastPeriodicFamily T R)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (is : List ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
      |iteratedPhaseOperator b theta R is ((x, s), h)| ≤ C := by
  let Q := iteratedPhaseOperator b theta R is
  have hQ : ContDiff ℝ ∞ Q := iteratedPhaseOperator_contDiff b theta R htheta hR is
  have hQp : IsFastPeriodicFamily T Q := iteratedPhaseOperator_periodic b theta R htheta hR T hRp is
  let B : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ := fun z => Q ((z.1.1, z.2), z.1.2)
  have hB : Continuous B := hQ.continuous.comp
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  obtain ⟨C, hC, hbound⟩ := PeriodicBounds.exists_norm_bound_global (K ×ˢ Icc (-1 : ℝ) 1)
    (hK.prod isCompact_Icc) T hT B hB (fun z hz => by
      intro s
      convert! hQp z.2 z.1 s using 1)
  refine ⟨C, hC, fun x hx s h hh => ?_⟩
  have hb := hbound (x, h) ⟨hx, abs_le.mp hh⟩ s
  exact hb

theorem physicalNormalizedResidual_eventuallyEq_remainder
    (p h : ℝ) (hh : 0 < h) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (x : EuclideanSpace ℝ ι) (hx : x ∈ U)
    (M : ℕ) (c : ℝ) (hc : 0 < c)
    (hfactor : ∀ y ∈ U, ∀ s,
      c < ‖normalizedGradientFamily a b ell theta W ((y, s), h)‖ →
      independentApproximationResidual p h a b logWeight (amplitudeFamilyAt ell h)
        (amplitudeFamilyAt theta h) (profileFamilyAt W h) (y, s) = h ^ (M + 1) * R ((y, s), h))
    (hn : c < ‖normalizedGradientFamily a b ell theta W
      ((x, approximationPhase h b (amplitudeFamilyAt theta h) x), h)‖) :
    physicalNormalizedResidual p h a b logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
      (profileFamilyAt W h) =ᶠ[nhds x] fun y => h ^ (M + 1) * phaseFamilyPullback b theta R h y := by
  have heh : ContDiff ℝ ∞ (amplitudeFamilyAt ell h) := by
    convert! hell.comp (contDiff_id.prodMk contDiff_const) using 1
  have hth : ContDiff ℝ ∞ (amplitudeFamilyAt theta h) := by
    convert! htheta.comp (contDiff_id.prodMk contDiff_const) using 1
  have hWh : ContDiff ℝ ∞ (profileFamilyAt W h) := by
    convert! hW.comp (contDiff_id.prodMk contDiff_const) using 1
  let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y => normalizedGradientFamily a b ell theta W
    ((y, approximationPhase h b (amplitudeFamilyAt theta h) y), h)
  have hG : Continuous G := (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW).continuous.comp
    ((continuous_id.prodMk (approximationPhase_contDiff h b _ hth).continuous).prodMk continuous_const)
  have hgood : IsOpen {y | c < ‖G y‖} := isOpen_lt continuous_const hG.norm
  filter_upwards [hU.mem_nhds hx, hgood.mem_nhds hn] with y hyU hyn
  have hne : normalizedApproximationGradient h a b (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
      (profileFamilyAt W h) (y, approximationPhase h b (amplitudeFamilyAt theta h) y) ≠ 0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans hc hyn))
  rw [physicalNormalizedResidual_eq p h hh a b logWeight _ _ _ hlog heh hth hWh y hne]
  exact hfactor y hyU _ hyn

theorem scaled_derivative_physicalNormalizedResidual
    (p h : ℝ) (hh : 0 < h) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (x : EuclideanSpace ℝ ι) (M : ℕ) (is : List ι)
    (heq : physicalNormalizedResidual p h a b logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
      (profileFamilyAt W h) =ᶠ[nhds x] fun y => h ^ (M + 1) * phaseFamilyPullback b theta R h y) :
    h ^ is.length * iteratedCoordinateDerivative is
      (physicalNormalizedResidual p h a b logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
        (profileFamilyAt W h)) x =
      h ^ (M + 1) * phaseFamilyPullback b theta (iteratedPhaseOperator b theta R is) h x := by
  have hloc := (iteratedCoordinateDerivative_congr_of_eventuallyEq is _ _ x heq).eq_of_nhds
  rw [hloc, iteratedCoordinateDerivative_const_mul is (h ^ (M + 1)) _
    (phaseFamilyPullback_contDiff b theta R htheta hR h)]
  calc
    _ = h ^ (M + 1) * (h ^ is.length * iteratedCoordinateDerivative is (phaseFamilyPullback b theta R h) x) := by ring
    _ = _ := by rw [scaled_iterated_coordinateDerivative_phaseFamilyPullback b theta R htheta hR h hh.ne' is x]

theorem iteratedPhaseOperator_uniform_bound_order
    (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (T : ℝ) (hT : 0 < T) (hRp : IsFastPeriodicFamily T R)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ r, ∀ is : Fin k → ι, ∀ x ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
      |iteratedPhaseOperator b theta R (List.ofFn is) ((x, s), h)| ≤ C := by
  classical
  have hexist (w : Σ k : Fin (r + 1), Fin k.val → ι) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ s h : ℝ, |h| ≤ 1 →
        |iteratedPhaseOperator b theta R (List.ofFn w.2) ((x, s), h)| ≤ C :=
    iteratedPhaseOperator_uniform_bound b theta R htheta hR T hT hRp K hK (List.ofFn w.2)
  choose C hC hbound using hexist
  refine ⟨∑ w, C w, Finset.sum_nonneg (fun w hw => hC w), ?_⟩
  intro k hk is x hx s h hh
  let w : Σ k : Fin (r + 1), Fin k.val → ι := ⟨⟨k, by omega⟩, is⟩
  exact (hbound w x hx s h hh).trans (Finset.single_le_sum (fun v hv => hC v) (Finset.mem_univ w))

/-- Supremum of the absolute values of all actual scaled coordinate
partials of orders at most r, including zero as a harmless empty-set
convention. Ordered coordinate words include every classical multi-index. -/
def scaledCoordinateCNorm (h : ℝ) (r : ℕ) (K : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  sSup (({0} : Set ℝ) ∪ {v | ∃ (k : ℕ), k ≤ r ∧ ∃ (is : Fin k → ι)
    (x : EuclideanSpace ℝ ι), x ∈ K ∧ v = |h ^ k * iteratedCoordinateDerivative (List.ofFn is) f x|})

theorem scaledCoordinateCNorm_le (h : ℝ) (r : ℕ) (K : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k ≤ r, ∀ is : Fin k → ι, ∀ x ∈ K,
      |h ^ k * iteratedCoordinateDerivative (List.ofFn is) f x| ≤ C) :
    scaledCoordinateCNorm h r K f ≤ C := by
  unfold scaledCoordinateCNorm
  refine csSup_le ⟨0, Or.inl (by simp)⟩ ?_
  intro v hv
  rcases hv with hv | ⟨k, hk, is, x, hx, rfl⟩
  · have hv0 : v = 0 := mem_singleton_iff.mp hv
    simpa only [hv0] using hC
  · exact hbound k hk is x hx

def scaledCoordinateLInftyCNorm (h : ℝ) (r : ℕ) (K : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ) : ENNReal :=
  sSup (({0} : Set ENNReal) ∪ {v | ∃ (k : ℕ), k ≤ r ∧ ∃ (is : Fin k → ι),
    v = (MeasureTheory.eLpNormEssSup (fun x => h ^ k *
      iteratedCoordinateDerivative (List.ofFn is) f x) (MeasureTheory.volume.restrict K))})

theorem scaledCoordinateLInftyCNorm_le (h : ℝ) (r : ℕ) (K : Set (EuclideanSpace ℝ ι))
    (hK : MeasurableSet K) (f : EuclideanSpace ℝ ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k ≤ r, ∀ is : Fin k → ι, ∀ x ∈ K,
      |h ^ k * iteratedCoordinateDerivative (List.ofFn is) f x| ≤ C) :
    scaledCoordinateLInftyCNorm h r K f ≤ ENNReal.ofReal C := by
  unfold scaledCoordinateLInftyCNorm
  apply sSup_le
  intro v hv
  rcases hv with hv | ⟨k, hk, is, rfl⟩
  · have hv0 : v = 0 := mem_singleton_iff.mp hv
    simp only [hv0, zero_le]
  · apply MeasureTheory.eLpNormEssSup_le_of_ae_bound
    filter_upwards [MeasureTheory.ae_restrict_mem hK] with x hx
    exact hbound k hk is x hx

end

end WeightedCalderon.Profile
