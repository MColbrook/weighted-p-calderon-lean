module
public import MetricVolumeL2Load
public import NativeMetricSourceL2Reading
/-! True metric-L2 readings of compact physical tests and exact density
normalization. Compact SPD bounds derive BOTH measure comparisons; no AE
equivalence or test-source conversion certificate is supplied. Any actual
normalizer with the genuine rho*f reading gives the SAME native compact
weighted test source. This anchors metric forcing in the actual Q kernels.
Codex AI; attributed compact metric positivity,
Mathlib with-density/Lp measure change and actual compact test sources reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped Sobolev ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_metric_volume_ae_iff
    {n : ℕ} (O : Opens (X n)) (hOb : Bornology.IsBounded (O : Set (X n)))
    (g : MetricField n) (hg : SmoothMetric univ g) (P : X n→Prop) :
    (∀ᵐ x ∂metricVolumeMeasure (O : Set (X n)) g,P x) ↔
      ∀ᵐ x ∂volume.restrict (O : Set (X n)),P x := by
  obtain ⟨c,R,hc,_hR,hBounds⟩ :=
    exists_positive_metric_volume_density_bounds O hOb g hg
  have hlo : ∀ᵐ x ∂volume.restrict (O : Set (X n)),c≤chartVolume g x := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact (hBounds x (subset_closure hx)).1
  have hMeasure : volume.restrict (O : Set (X n))≤
      (ENNReal.ofReal c)⁻¹ • metricVolumeMeasure (O : Set (X n)) g :=
    measure_le_scaled_positive_density _ _ c hc hlo
  constructor
  · intro h
    exact ae_mono hMeasure (Measure.ae_smul_measure h ((ENNReal.ofReal c)⁻¹))
  · intro h
    exact (withDensity_absolutelyContinuous (volume.restrict (O : Set (X n)))
      (fun x => ENNReal.ofReal (chartVolume g x))).ae_le h

theorem exists_actual_dx_to_metric_L2_inclusion
    {n : ℕ} (O : Opens (X n)) (hOb : Bornology.IsBounded (O : Set (X n)))
    (g : MetricField n) (hg : SmoothMetric univ g) :
    ∃ I : Lp ℝ 2 (volume.restrict (O : Set (X n))) →L[ℝ]
        Lp ℝ 2 (metricVolumeMeasure (O : Set (X n)) g),
      ∀ f,(I f : X n→ℝ)=ᵐ[metricVolumeMeasure (O : Set (X n)) g] f := by
  obtain ⟨c,R,_hc,_hR,hBounds⟩ :=
    exists_positive_metric_volume_density_bounds O hOb g hg
  have hhi : ∀ᵐ x ∂volume.restrict (O : Set (X n)),chartVolume g x≤R := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact (hBounds x (subset_closure hx)).2
  have hMeasure : metricVolumeMeasure (O : Set (X n)) g≤
      ENNReal.ofReal R • volume.restrict (O : Set (X n)) := by
    change (volume.restrict (O : Set (X n))).withDensity
      (fun x => ENNReal.ofReal (chartVolume g x))≤_
    rw [←withDensity_const]
    exact withDensity_mono (hhi.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx))
  refine ⟨Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hMeasure,?_⟩
  intro f
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hMeasure f

theorem exists_actual_metric_compact_test_source
    {m : ℕ} (O : Opens (X (m+1)))
    (hOb : Bornology.IsBounded (O : Set (X (m+1))))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g) (φ : SmoothTest O) :
    ∃ F : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g),
      (F : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure (O : Set (X (m+1))) g] φ ∧
      ∀ (N : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g) →L[ℝ]
          DerivLp (m+1) 2 (O : Set (X (m+1)))),
        (∀ f,(N f : X (m+1)→ℝ)=ᵐ[volume.restrict (O : Set (X (m+1)))]
          (fun x => chartVolume g x*f x)) →
        N F=compactTestSource O hOb
          (localNativeTestMultiplier (Nat.succ_pos m) O (chartVolume g)
            ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ) := by
  obtain ⟨I,hI⟩ := exists_actual_dx_to_metric_L2_inclusion O hOb g hg
  let F := I (compactTestSource O hOb φ)
  have hBase : (F : X (m+1)→ℝ)
      =ᵐ[metricVolumeMeasure (O : Set (X (m+1))) g] φ :=
    (hI _).trans ((withDensity_absolutelyContinuous
      (volume.restrict (O : Set (X (m+1))))
      (fun x => ENNReal.ofReal (chartVolume g x))).ae_le
        (compactTestSource_ae O hOb φ))
  have hBaseDx := (actual_metric_volume_ae_iff O hOb g hg _).mp hBase
  refine ⟨F,hBase,?_⟩
  intro N hN
  apply Lp.ext
  filter_upwards [hN F,hBaseDx,
    compactTestSource_ae O hOb
      (localNativeTestMultiplier (Nat.succ_pos m) O (chartVolume g)
        ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ)] with x hNx hFx hφx
  rw [hNx,hFx,hφx,localNativeTestMultiplier_apply]
  exact mul_comm _ _

end WeightedCalderon.PhysicalExterior
