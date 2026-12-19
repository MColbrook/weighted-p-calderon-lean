module
public import PositiveDensityL2Load
public import ConductivityMetricVolume

/-! Actual metric-volume forcing normalization on every bounded open region,
including a disconnected physical exterior. Compactness and the genuine
smooth SPD metric construct positive density bounds BEFORE all sources.
EVERY rough L2(dV_g) datum is sent by ONE bounded linear map to L2(dx),
with true integrability and the unchanged physical load pairing.
No density bound or source conversion is a supplied certificate.
Codex AI; attributed true metric volume and
pinned compact extrema, measure-comparison and L2 multiplier proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem exists_positive_metric_volume_density_bounds
    (O : Opens (CalderonN.X n)) (hOb : Bornology.IsBounded (O : Set (CalderonN.X n)))
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric univ g) :
    ∃ c R : ℝ,0<c ∧ 0<R ∧
      ∀ x∈closure (O : Set (CalderonN.X n)),
        c≤CalderonN.chartVolume g x ∧ CalderonN.chartVolume g x≤R := by
  have hK := hOb.isCompact_closure
  have hCont : ContinuousOn (CalderonN.chartVolume g)
      (closure (O : Set (CalderonN.X n))) :=
    (CalderonN.contDiffOn_metric_volume hg).continuousOn.mono (subset_univ _)
  by_cases hne : (closure (O : Set (CalderonN.X n))).Nonempty
  · obtain ⟨x,hx,hMin⟩ := hK.exists_isMinOn hne hCont
    obtain ⟨y,hy,hMax⟩ := hK.exists_isMaxOn hne hCont
    refine ⟨CalderonN.chartVolume g x,max 1 (CalderonN.chartVolume g y),?_,
      zero_lt_one.trans_le (le_max_left _ _),?_⟩
    · exact Real.sqrt_pos.mpr (hg.2 x (mem_univ x)).det_pos
    · intro z hz
      exact ⟨hMin hz,(hMax hz).trans (le_max_right _ _)⟩
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

theorem exists_metric_volume_L2_load_normalizer
    (O : Opens (CalderonN.X n)) (hOb : Bornology.IsBounded (O : Set (CalderonN.X n)))
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric univ g) :
    ∃ N : Lp ℝ 2 (metricVolumeMeasure (O : Set (CalderonN.X n)) g) →L[ℝ]
        Lp ℝ 2 (volume.restrict (O : Set (CalderonN.X n))),
      (∀ f : Lp ℝ 2 (metricVolumeMeasure (O : Set (CalderonN.X n)) g),
        (N f : CalderonN.X n → ℝ)
          =ᵐ[volume.restrict (O : Set (CalderonN.X n))]
            fun x => CalderonN.chartVolume g x*f x) ∧
      ∀ (f : Lp ℝ 2 (metricVolumeMeasure (O : Set (CalderonN.X n)) g))
        (u : Lp ℝ 2 (volume.restrict (O : Set (CalderonN.X n)))),
        Integrable (fun x => f x*u x) (metricVolumeMeasure (O : Set (CalderonN.X n)) g) ∧
        (∫ x,N f x*u x ∂volume.restrict (O : Set (CalderonN.X n))) =
          ∫ x,f x*u x ∂metricVolumeMeasure (O : Set (CalderonN.X n)) g := by
  obtain ⟨c,R,hc,hR,hBounds⟩ := exists_positive_metric_volume_density_bounds O hOb g hg
  have hgO : CalderonN.SmoothMetric (O : Set (CalderonN.X n)) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  have hρ : AEStronglyMeasurable (CalderonN.chartVolume g)
      (volume.restrict (O : Set (CalderonN.X n))) :=
    (chartVolume_aemeasurable O.isOpen g hgO).aestronglyMeasurable
  have hlo : ∀ᵐ x ∂volume.restrict (O : Set (CalderonN.X n)),
      c≤CalderonN.chartVolume g x := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact (hBounds x (subset_closure hx)).1
  have hhi : ∀ᵐ x ∂volume.restrict (O : Set (CalderonN.X n)),
      CalderonN.chartVolume g x≤R := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact (hBounds x (subset_closure hx)).2
  let N := positiveDensityLoadNormalizer
    (volume.restrict (O : Set (CalderonN.X n))) (CalderonN.chartVolume g)
      hρ c R hc hR.le hlo hhi
  refine ⟨N,?_,?_⟩
  · intro f
    exact positiveDensityLoadNormalizer_apply_ae
      (volume.restrict (O : Set (CalderonN.X n))) (CalderonN.chartVolume g)
        hρ c R hc hR.le hlo hhi f
  · intro f u
    exact positiveDensityLoadNormalizer_pairing
      (volume.restrict (O : Set (CalderonN.X n))) (CalderonN.chartVolume g)
        hρ c R hc hR.le hlo hhi f u

end WeightedCalderon.PhysicalExterior
