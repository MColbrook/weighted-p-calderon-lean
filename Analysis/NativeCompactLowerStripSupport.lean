module

public import NativeLowerTailTraceMeasure

/-! The actual compact lower set, its finite measure and true strip support.
The set is literally tsupport(eta) intersect {native N<k}; its finite
measure follows from the real compact cutoff support. Genuine scalar
clamp values give the exact height k-lo and zero outside the lower set.
Actual weak strip rows give zero of every cutoff-weighted derivative
there. No support, measure, norm or energy certificate is assumed.
Codex AI; attributed Mathlib Lp measurability and
native actual two-level strip calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

def nativeCompactLowerSet {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (N : WkpSpaceOn n 1 2 Ω) (k : ℝ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  tsupport η.toFun ∩ {x | wkpBaseCoordinateCLM N x < k}

theorem nativeCompactLowerSet_measurable_finite {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (N : WkpSpaceOn n 1 2 Ω) (k : ℝ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    MeasurableSet (nativeCompactLowerSet N k η) ∧
      domainMeasure n Ω (nativeCompactLowerSet N k η) ≠ ∞ := by
  have hLower : MeasurableSet {x | wkpBaseCoordinateCLM N x < k} :=
    measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
  refine ⟨η.hasCompactSupport.isClosed.measurableSet.inter hLower,?_⟩
  apply ne_of_lt
  calc
    domainMeasure n Ω (nativeCompactLowerSet N k η) ≤
        domainMeasure n Ω (tsupport η.toFun) := measure_mono inter_subset_left
    _ ≤ volume (tsupport η.toFun) := Measure.restrict_apply_le _ _
    _ < ∞ := η.hasCompactSupport.measure_lt_top

theorem native_compact_lower_strip_height_support {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (N T : WkpSpaceOn n 1 2 Ω) (lo k : ℝ) (hlok : lo ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hT : ∀ᵐ x ∂domainMeasure n Ω,x ∈ tsupport η.toFun →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hDT : ∀ᵐ x ∂domainMeasure n Ω,η.toFun x ≠ 0 → ∀ i,
      wkpCoordinateCLM (singleDerivIndex n i) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex n i) N x else 0) :
    (∀ᵐ x ∂domainMeasure n Ω,x ∈ nativeCompactLowerSet N k η →
      0 ≤ wkpBaseCoordinateCLM T x ∧ |wkpBaseCoordinateCLM T x| ≤ k-lo) ∧
    (∀ᵐ x ∂domainMeasure n Ω,x ∈ tsupport η.toFun →
      x ∉ nativeCompactLowerSet N k η → wkpBaseCoordinateCLM T x=0) ∧
    (∀ᵐ x ∂domainMeasure n Ω,η.toFun x ≠ 0 →
      x ∉ nativeCompactLowerSet N k η → ∀ i,wkpCoordinateCLM (singleDerivIndex n i) T x=0) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hT] with x hx
    intro hE
    have hs : x ∈ tsupport η.toFun := hE.1
    have hclow : lo ≤ min (max (wkpBaseCoordinateCLM N x) lo) k :=
      le_min (le_max_right _ _) hlok
    have hck : min (max (wkpBaseCoordinateCLM N x) lo) k ≤ k := min_le_right _ _
    rw [hx hs]
    refine ⟨sub_nonneg.mpr hck,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hck)]
    linarith only [hclow]
  · filter_upwards [hT] with x hx
    intro hs hE
    have hNk : k ≤ wkpBaseCoordinateCLM N x := by
      by_contra hh
      apply hE
      exact ⟨hs,lt_of_not_ge hh⟩
    rw [hx hs,min_eq_right (hNk.trans (le_max_left _ _)),sub_self]
  · filter_upwards [hDT] with x hx
    intro hηx hE i
    have hNk : k ≤ wkpBaseCoordinateCLM N x := by
      by_contra hh
      apply hE
      exact ⟨subset_tsupport η.toFun hηx,lt_of_not_ge hh⟩
    rw [hx hηx i,if_neg (by intro h;exact (not_lt_of_ge hNk) h.2)]

end WeightedCalderon.CriticalRegularity
