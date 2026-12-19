module

public import BoundaryConormalCovariance
public import LinearizedConormal
public import InteriorMetricClosure
public import ChartBoundaryCauchy

/-! Genuine nonlinear boundary Cauchy data identify the backgrounds under
an actual local metric isometry. The original nonlinear conormal densities
are literal common-chart flux densities. The (p-1) background identity,
actual boundary Piola row and true metric pullback prove linear conormal
matching; the actual curved-boundary Cauchy theorem then applies.
Only interior metric equality is required. No background-matching,
conormal covariance, orientation or boundary-first-jet conclusion is
supplied as a hypothesis. The actual isometry remains an input.
Author: Codex AI; all earlier pinned reuse and
actual scalar unique-continuation attribution is retained in the imports. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem chartConormalDensity_congr_metric_value
    (g k : CalderonN.MetricField n) (H : Space n → Space n)
    (u : Space n → ℝ) (i : Fin n) (y : Space n) (heq : g (H y) = k (H y)) :
    chartConormalDensity g H u i y = chartConormalDensity k H u i y := by
  simp only [chartConormalDensity,CalderonN.divergenceFlux,CalderonN.divergenceCoeff,
    CalderonN.chartVolume,heq]

 theorem backgrounds_match_near_boundary_of_nonlinear_chart_flux
    (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (Ω U V : Set (Space n)) (hΩ : IsOpen Ω) (hU : IsOpen U) (hV : IsOpen V)
    (γs γt us ut : Space n → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs U) (hγt : ContDiffOn ℝ ∞ γt V)
    (hus : ContDiffOn ℝ ∞ us U) (hut : ContDiffOn ℝ ∞ ut V)
    (hγspos : ∀ x ∈ U, 0 < γs x) (hγtpos : ∀ x ∈ V, 0 < γt x)
    (hns : ∀ x ∈ U, gradient us x ≠ 0) (hnt : ∀ x ∈ V, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest ⟨U ∩ Ω,hU.inter hΩ⟩,
      (∫ x : Space n, ⟪flux p (γs x) (gradient us x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest ⟨V ∩ Ω,hV.inter hΩ⟩,
      (∫ x : Space n, ⟪flux p (γt x) (gradient ut x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U) (hMap : MapsTo F U V)
    (hInterior : MapsTo F (U ∩ Ω) Ω) (hfix : EqOn F id (U ∩ frontier Ω))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F) (U ∩ Ω))
    (hDir : EqOn us ut (U ∩ frontier Ω))
    (hFlux : EqOn (nonlinearChartConormalDensity p γs us e.symm i)
      (nonlinearChartConormalDensity p γt ut e.symm i)
        (CalderonPatch.boundaryFace (e.target ∩ e.symm ⁻¹' U) i))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn us (ut ∘ F) (Metric.ball P r ∩ Ω) := by
  let gs := linearizedMetric p γs (gradient us)
  let gt := linearizedMetric p γt (gradient ut)
  have hgs : CalderonN.SmoothMetric U gs := smoothMetric_linearized hU p hp γs (gradient us)
    hγs (NonlinearRegularity.gradient_contDiffOn_infty U hU us hus) hγspos hns
  have hgt : CalderonN.SmoothMetric V gt := smoothMetric_linearized hV p hp γt (gradient ut)
    hγt (NonlinearRegularity.gradient_contDiffOn_infty V hV ut hut) hγtpos hnt
  have hJ (x : Space n) (hx : x ∈ U ∩ Ω) : (CalderonN.coordinateJacobian F x).det ≠ 0 :=
    coordinateJacobian_det_ne_zero_of_positive_pullback gs gt F x (hgs.2 x hx.1) (hmetric hx)
  have hHs := background_harmonic_of_nonlinear_weak_equation hn ⟨U ∩ Ω,hU.inter hΩ⟩ p hp
    γs us (hγs.mono inter_subset_left) (hus.mono inter_subset_left)
    (fun x hx ↦ hγspos x hx.1) (fun x hx ↦ hns x hx.1) heqs
  have hHt := background_harmonic_of_nonlinear_weak_equation hn ⟨V ∩ Ω,hV.inter hΩ⟩ p hp
    γt ut (hγt.mono inter_subset_left) (hut.mono inter_subset_left)
    (fun x hx ↦ hγtpos x hx.1) (fun x hx ↦ hnt x hx.1) heqt
  have hHu : EqOn (CalderonN.laplace gs us) 0 (U ∩ Ω) := hHs.2
  have hHv : EqOn (CalderonN.laplace gs (ut ∘ F)) 0 (U ∩ Ω) := by
    intro x hx
    calc
      _ = CalderonN.laplace (CalderonN.pullbackMetric gt F) (ut ∘ F) x :=
        CalderonN.laplace_congrOn (hU.inter hΩ) hmetric (fun _ _ ↦ rfl) hx
      _ = CalderonN.laplace gt ut (F x) :=
        laplace_pullbackMetric_of_contDiffOn hV hU gt hgt F hF hMap ut hut x hx.1 (hJ x hx)
      _ = 0 := hHt.2 (F x) ⟨hMap hx.1,hInterior hx⟩
  have hDirF : EqOn us (ut ∘ F) (U ∩ frontier Ω) := by
    intro x hx
    have hFx : F x = x := hfix hx
    change us x = ut (F x)
    rw [hFx]
    exact hDir hx
  have hFluxF : EqOn (chartConormalDensity gs e.symm us i)
      (chartConormalDensity gs e.symm (ut ∘ F) i)
        (CalderonPatch.boundaryFace (e.target ∩ e.symm ⁻¹' U) i) := by
    intro y hy
    let x := e.symm y
    have hxU : x ∈ U := hy.1.2
    have hxe : x ∈ e.source := e.map_target hy.1.1
    have hxF : x ∈ frontier Ω := inverse_chart_face_mem_frontier Ω e i hside y ⟨hy.1.1,hy.2⟩
    have hFx : F x = x := hfix ⟨hxU,hxF⟩
    have hxV : x ∈ V := by simpa only [hFx] using hMap hxU
    have hmet := metric_pullback_eq_on_interior_closure Ω U V hU hV gs gt hgs hgt F hF hMap
      hmetric x hxU hxF.1
    have hJx := coordinateJacobian_det_ne_zero_of_positive_pullback gs gt F x (hgs.2 x hxU) hmet
    have hUt : DifferentiableAt ℝ ut x :=
      (hut.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hxV)
    have hcov := actual_boundary_chart_conormal_invariant Ω U hU e he hei i hside F hF hfix
      hInterior x hxU hxe hxF hJx gt ut hUt
    have hEx : e x = y := e.right_inv hy.1.1
    rw [hEx] at hcov
    calc
      _ = (p-1) * nonlinearChartConormalDensity p γs us e.symm i y :=
        chartConormal_linearized_background hn p hp γs us e.symm i y (hγspos x hxU) (hns x hxU)
      _ = (p-1) * nonlinearChartConormalDensity p γt ut e.symm i y := congrArg (fun t : ℝ ↦ (p-1)*t) (hFlux hy)
      _ = chartConormalDensity gt e.symm ut i y :=
        (chartConormal_linearized_background hn p hp γt ut e.symm i y (hγtpos x hxV) (hnt x hxV)).symm
      _ = chartConormalDensity (CalderonN.pullbackMetric gt F) e.symm (ut ∘ F) i y := hcov.symm
      _ = chartConormalDensity gs e.symm (ut ∘ F) i y :=
        (chartConormalDensity_congr_metric_value gs (CalderonN.pullbackMetric gt F) e.symm (ut ∘ F) i y hmet).symm
  exact eqOn_near_physical_boundary_of_chart_conormal Ω U hU gs hgs e he hei i hside us (ut ∘ F)
    hus (hut.comp hF hMap) hHu hHv hDirF hFluxF P hPU hPe
    (chart_coordinate_zero_at_frontier Ω e he i hside P hPe hP)

end WeightedCalderon.ConductivityMetric
