module
public import CompactGreenChartTests
public import Proof.CalderonN.GreenRestriction
import Mathlib.Tactic

/-! Exact transport of an actual inhomogeneous metric point law through a
genuine smooth local chart. The density and inverse sign are retained.
Local integrability and all compact-test pairings are proved under transport;
the normal model caller must supply its separately proved point law.
New assembly: Codex AI. Reuses independently reviewed
OpenAICalderon BSD-3-Clause metric calculus and Mathlib Apache-2.0 integration. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory CalderonN
open WeightedCalderon.GreenSource
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => X (m+1)

theorem chartTest_forward_laplace
    (c : OpenPartialHomeomorph E E)
    (hc : ContDiffOn ℝ ∞ c c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target)
    (g : MetricField (m+1)) (hg : SmoothMetric c.target g)
    (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (z : E) (hz : z ∈ c.source) :
    laplace (pullbackMetric g c) (chartTest c psi) z = laplace g psi (c z) := by
  have hJac := coordinateJacobian_det_ne_zero
    (fderiv_bijective_of_smooth_local_chart hc hcs hz)
  have hCov := WeightedCalderon.ConductivityMetric.laplace_pullbackMetric_of_contDiffOn
    c.open_target c.open_source g hg c hc (fun x hx => c.map_source hx)
    psi hpsi.contDiffOn z hz hJac
  have hEq : EqOn (chartTest c psi) (psi ∘ c) c.source := by
    intro x hx
    exact indicator_of_mem hx _
  exact (laplace_congrOn c.open_source (fun _ _ => rfl) hEq hz).trans hCov

theorem metricChart_compact_pairing
    (c : OpenPartialHomeomorph E E)
    (hc : ContDiffOn ℝ ∞ c c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target)
    (g : MetricField (m+1)) (hg : SmoothMetric c.target g)
    (F psi : E → ℝ) (hF : LocallyIntegrableOn F c.source)
    (hpsi : ContDiff ℝ ∞ psi) (hcpsi : HasCompactSupport psi)
    (hspsi : tsupport psi ⊆ c.target) :
    Integrable (fun x => F (c.symm x) * psi x) (chartVolumeMeasure c.target g) ∧
      (∫ z,F z * chartTest c psi z
        ∂chartVolumeMeasure c.source (pullbackMetric g c)) =
      ∫ x,F (c.symm x) * psi x ∂chartVolumeMeasure c.target g := by
  have hJac : ∀ z ∈ c.source,(coordinateJacobian c z).det ≠ 0 :=
    fun z hz => coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hc hcs hz)
  have hgN := smoothMetric_pullbackMetric_of_contDiffOn
    c.open_source hg hc (fun z hz => c.map_source hz) hJac
  have hFT : LocallyIntegrableOn (F ∘ c.symm) c.target :=
    locallyIntegrableOn_comp_smooth_chart_inverse c hc hcs hgN hF
  have hInt := integrable_compactProduct_metricVolume
    c.open_target hg hFT hpsi.continuous hcpsi hspsi
  refine ⟨hInt,?_⟩
  have hChange := integral_comp_smooth_chart_inverse_metricVolume c.symm hc g hInt
  change (∫ z,F (c.symm (c z)) * psi (c z)
    ∂chartVolumeMeasure c.source (pullbackMetric g c)) =
      ∫ x,F (c.symm x) * psi x ∂chartVolumeMeasure c.target g at hChange
  refine (integral_congr_ae ?_).trans hChange
  have hAE : ∀ᵐ z ∂chartVolumeMeasure c.source (pullbackMetric g c),z ∈ c.source :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem c.open_source.measurableSet)
  filter_upwards [hAE] with z hz
  simp only [chartTest,indicator_of_mem hz,Function.comp_apply,c.left_inv hz]

theorem metric_point_law_transport_through_chart
    (c : OpenPartialHomeomorph E E)
    (hc : ContDiffOn ℝ ∞ c c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target)
    (g : MetricField (m+1)) (hg : SmoothMetric c.target g)
    (p : E) (hp : p ∈ c.source)
    (f F : E → ℝ) (hf : LocallyIntegrableOn f c.source)
    (hF : LocallyIntegrableOn F c.source)
    (hLaw : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ c.source →
      (∫ z,f z * (-laplace (pullbackMetric g c) phi z)
        ∂chartVolumeMeasure c.source (pullbackMetric g c)) =
      phi p + ∫ z,F z * phi z
        ∂chartVolumeMeasure c.source (pullbackMetric g c)) :
    LocallyIntegrableOn (f ∘ c.symm) c.target ∧
      ∀ psi : E → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi →
        tsupport psi ⊆ c.target →
        Integrable (fun x => f (c.symm x) * (-laplace g psi x))
          (chartVolumeMeasure c.target g) ∧
        Integrable (fun x => F (c.symm x) * psi x)
          (chartVolumeMeasure c.target g) ∧
        (∫ x,f (c.symm x) * (-laplace g psi x)
          ∂chartVolumeMeasure c.target g) =
          psi (c p) + ∫ x,F (c.symm x) * psi x
            ∂chartVolumeMeasure c.target g := by
  have hJac : ∀ z ∈ c.source,(coordinateJacobian c z).det ≠ 0 :=
    fun z hz => coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hc hcs hz)
  have hgN := smoothMetric_pullbackMetric_of_contDiffOn
    c.open_source hg hc (fun z hz => c.map_source hz) hJac
  have hfT : LocallyIntegrableOn (f ∘ c.symm) c.target :=
    locallyIntegrableOn_comp_smooth_chart_inverse c hc hcs hgN hf
  refine ⟨hfT,?_⟩
  intro psi hpsi hcpsi hspsi
  let phi := chartTest c psi
  have hphi := contDiff_chartTest_euclidean c hc hpsi hcpsi hspsi
  have hcphi := hasCompactSupport_chartTest c hcpsi hspsi
  have hsphi : tsupport phi ⊆ c.source := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := tsupport_chartTest_subset c hcpsi hspsi hz
    exact c.map_target (hspsi hx)
  have hInt := integrable_laplace_product_metricVolume
    c.open_target hg hfT hpsi hcpsi hspsi
  obtain ⟨hSourceInt,hSourcePair⟩ :=
    metricChart_compact_pairing c hc hcs g hg F psi hF hpsi hcpsi hspsi
  refine ⟨hInt,hSourceInt,?_⟩
  have hChange := integral_comp_smooth_chart_inverse_metricVolume c.symm hc g hInt
  change (∫ z,f (c.symm (c z)) * (-laplace g psi (c z))
    ∂chartVolumeMeasure c.source (pullbackMetric g c)) =
      ∫ x,f (c.symm x) * (-laplace g psi x)
        ∂chartVolumeMeasure c.target g at hChange
  have hL : (∫ x,f (c.symm x) * (-laplace g psi x)
      ∂chartVolumeMeasure c.target g) =
      ∫ z,f z * (-laplace (pullbackMetric g c) phi z)
        ∂chartVolumeMeasure c.source (pullbackMetric g c) := by
    rw [← hChange]
    apply integral_congr_ae
    have hAE : ∀ᵐ z ∂chartVolumeMeasure c.source (pullbackMetric g c),z ∈ c.source :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem c.open_source.measurableSet)
    filter_upwards [hAE] with z hz
    rw [c.left_inv hz]
    exact congrArg (fun t : ℝ => f z * (-t))
      (chartTest_forward_laplace c hc hcs g hg psi hpsi z hz).symm
  rw [hL,hLaw phi hphi hcphi hsphi]
  have hValue : phi p = psi (c p) := indicator_of_mem hp _
  rw [hValue]
  exact congrArg (fun t : ℝ => psi (c p) + t) hSourcePair

end WeightedCalderon.DistributionRegularity
