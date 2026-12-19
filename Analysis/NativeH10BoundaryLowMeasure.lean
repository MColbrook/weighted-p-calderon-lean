module

public import NativeH10ZeroExtensionBands

/-! A genuine exterior low-set anchor for native H10 functions.
The actual zero-extension representative is zero outside the halfspace;
a boundary-centered ball has exactly half its real volume outside it.
These function/measure facts yield a fixed low-set mass without a
smallness, trace-continuity or extended-PDE premise. The radius may be
arbitrary. Reuse: actual zero-extension identities, native even-reflection
band measure, Mathlib real-measure partition and monotonicity.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem nativeZeroH10_low_measure_ge_exterior {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (U : H10SpaceOn n Ω) (P : EuclideanSpace ℝ (Fin n)) (R a : ℝ) (ha : 0 ≤ a) :
    volume.real (ball P R \ Ω) ≤
      volume.real (ball P R ∩ {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ≤ a}) := by
  have hsets : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ ball P R \ Ω →
        x ∈ ball P R ∩ {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ≤ a} := by
    filter_upwards [nativeZeroH10_coordinate_ae hΩ U (baseIndex n 1)] with x hx hmem
    refine ⟨hmem.1,?_⟩
    change wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x=
      Ω.indicator (wkpBaseCoordinateCLM U.val) x at hx
    change wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ≤ a
    rw [hx,Set.indicator_of_notMem hmem.2]
    exact ha
  have hfinite : volume (ball P R ∩
      {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ≤ a}) ≠ (⊤ : ENNReal) :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  exact ENNReal.toReal_mono hfinite (measure_mono_ae hsets)

theorem native_halfspace_exterior_ball_real {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ) :
    volume.real (ball P R \ HalfSpace.upper n)=volume.real (ball P R)/2 := by
  have hh := nativeEvenH1_band_measure P hP R
    (0 : WkpSpaceOn n 1 2 (HalfSpace.upper n)) Set.univ MeasurableSet.univ
  simp only [Set.mem_univ,Set.setOf_true,inter_univ] at hh
  have hu : (domainMeasure n (HalfSpace.upper n)).real (ball P R)=
      volume.real (ball P R ∩ HalfSpace.upper n) := by
    simp only [domainMeasure,Measure.real,
      Measure.restrict_apply' (HalfSpace.isOpen_upper n).measurableSet]
  have hp := measureReal_inter_add_sdiff (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (s := ball P R) (HalfSpace.isOpen_upper n).measurableSet measure_ball_lt_top.ne
  linarith only [hh,hu,hp]

theorem nativeZeroH10_boundary_low_measure {n : ℕ} [Fact (0 < n)]
    (U : H10SpaceOn n (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R a : ℝ) (ha : 0 ≤ a) :
    volume.real (ball P R)/2 ≤
      volume.real (ball P R ∩ {x |
        wkpBaseCoordinateCLM (nativeZeroH10 (HalfSpace.isOpen_upper n).measurableSet U) x ≤ a}) := by
  rw [← native_halfspace_exterior_ball_real P hP R]
  exact nativeZeroH10_low_measure_ge_exterior (HalfSpace.isOpen_upper n).measurableSet U P R a ha

end WeightedCalderon.CriticalRegularity
