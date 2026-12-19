module

public import AnnularGreenSmoothChartIntegrability
public import AnnularGreenRestriction

/-! Exact smooth local chart covariance of the weaker genuine annular Green law. The original and target compact test Laplacians have PROVED support separation at the same pole; actual compact-annulus integrability replaces the stronger column-L1 field of root CompactGreenGermCoordinates. The SAME metric-volume change of variables, true Laplace covariance, off-diagonal smoothness and symmetry are retained. No column integrability, nonlinear native distribution pushforward, inverse or chart-kernel certificate is input. Codex AI adapts root's accepted full chart proof with its authorship disclosed, preserving pinned OpenAICalderon BSD-3-Clause and Mathlib Apache-2.0 calculus attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem AnnularGreenGerm.smoothChartPullback
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric e.source g)
    {G : Y × Y → ℝ} (hG : AnnularGreenGerm e.source g G) :
    AnnularGreenGerm e.target (CalderonN.pullbackMetric g e.symm)
      (fun p => G (e.symm p.1,e.symm p.2)) := by
  let g' := CalderonN.pullbackMetric g e.symm
  have hJac : ∀ x ∈ e.target, (CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
    fun x hx => CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx)
  have hMetric : CalderonN.SmoothMetric e.target g' :=
    smoothMetric_pullbackMetric_of_contDiffOn
      e.open_target hg hes (fun x hx => e.map_target hx) hJac
  have hmaps : MapsTo (Prod.map (e.symm : Y → Y) (e.symm : Y → Y))
      (CalderonN.OffDiagonal e.target) (CalderonN.OffDiagonal e.source) := by
    intro p hp
    exact ⟨e.map_target hp.1,e.map_target hp.2.1,
      fun h => hp.2.2 (e.symm.injOn hp.1 hp.2.1 h)⟩
  refine ⟨?_,?_,?_⟩
  · exact hG.1.comp ((hes.prodMap hes).mono
      (fun p hp => ⟨hp.1,hp.2.1⟩)) hmaps
  · intro p hp
    exact hG.2.1 _ (hmaps hp)
  · intro y hy u hu huc hus hSep

    let v := CalderonN.chartTest e u
    have hv : ContDiff ℝ ∞ v := contDiff_chartTest_euclidean e he hu huc hus
    have hvc : HasCompactSupport v := CalderonN.hasCompactSupport_chartTest e huc hus
    have hvs : tsupport v ⊆ e.source :=
      (CalderonN.tsupport_chartTest_subset e huc hus).trans
        (fun _ ⟨x,hx,hxy⟩ => hxy ▸ e.map_target (hus hx))
    have hSepOriginal : e.symm y ∉ tsupport (CalderonN.laplace g v) :=
      annular_laplace_chartTest_support_avoids e he hes hg hu huc hus hy hSep
    have hweak := hG.2.2 (e.symm y) (e.map_target hy) v hv hvc hvs hSepOriginal
    let f : Y → ℝ := fun x => G (x,e.symm y) * (-CalderonN.laplace g v x)
    let F : Y → ℝ := fun x => G (e.symm x,e.symm y) * (-CalderonN.laplace g' u x)
    let μ := CalderonN.chartVolumeMeasure e.source g
    let ν := CalderonN.chartVolumeMeasure e.target g'
    have hfi : Integrable f μ :=
      integrable_annular_laplace_product_metricVolume e.open_source hg hG.1
        (e.map_target hy) hv hvc hvs hSepOriginal
    have hAE : ∀ᵐ x ∂ν, x ∈ e.target :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem e.open_target.measurableSet)
    have hFun : (fun x => f (e.symm x)) =ᵐ[ν] F := by
      filter_upwards [hAE] with x hx
      dsimp only [f,F,v,g']
      rw [laplace_chartTest_in_smooth_chart e he hes hg hu huc hus hx]
    calc
      _ = ∫ x, F x ∂ν :=
        (CalderonN.integral_chartVolume e.open_target g' hMetric F).symm
      _ = ∫ x, f (e.symm x) ∂ν := integral_congr_ae hFun.symm
      _ = ∫ x, f x ∂μ :=
        integral_comp_smooth_chart_inverse_metricVolume e hes g hfi
      _ = ∫ x in e.source, f x * Real.sqrt (g x).det :=
        CalderonN.integral_chartVolume e.open_source g hg f
      _ = v (e.symm y) := hweak
      _ = u y := by
        simp only [v,CalderonN.chartTest,indicator_of_mem (e.map_target hy),
          Function.comp_apply,e.right_inv hy]

theorem AnnularGreenGerm.inSmoothSourceChart
    {Ω : Set Y} {g : CalderonN.MetricField (m+1)}
    (hΩ : IsOpen Ω) (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : AnnularGreenGerm Ω g G)
    (e : OpenPartialHomeomorph Y Y) (heΩ : e.source ⊆ Ω)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    AnnularGreenGerm e.target (CalderonN.pullbackMetric g e.symm)
      (fun p => G (e.symm p.1,e.symm p.2)) :=
  AnnularGreenGerm.smoothChartPullback e he hes
    ⟨fun i j => (hg.1 i j).mono heΩ,fun x hx => hg.2 x (heΩ hx)⟩
    (hG.restrict_congr_metric hΩ e.open_source heΩ hg (fun _ _ => rfl))

end WeightedCalderon.GreenSource
end
