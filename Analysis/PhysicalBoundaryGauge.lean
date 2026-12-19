module

public import BoundaryBackgroundMatch
public import InteriorBoundaryConformal
public import ConformalScalarGauge

/-! The boundary alternative of manuscript Lemma 6.2, with actual common
original nonlinear chart-flux data. Actual background Cauchy matching
under the genuine local metric isometry, proved tensor algebra, true
interior-only conformality, boundary Piola/Cauchy and the exact scalar
weight law give equality of F, backgrounds and weights on a physical
interior ball. The actual local isometry and actual original Dirichlet
and nonlinear flux equality remain inputs, as in the source lemma.
No background match, conormal covariance, orientation, full first jet or
exterior conformality is supplied as a certificate. All p>1, including
p=n, are retained; the metric/UCP branch explicitly requires n>2.
Author: Codex AI; all pinned proof attribution is
retained in the imports. -/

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

 theorem physical_gauge_eq_near_boundary_of_nonlinear_chart_flux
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
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r ∩ Ω) ∧
      EqOn us ut (Metric.ball P r ∩ Ω) ∧ EqOn γs γt (Metric.ball P r ∩ Ω) := by
  obtain ⟨r,hr,hBU,hmatch⟩ := backgrounds_match_near_boundary_of_nonlinear_chart_flux hn p hp
    Ω U V hΩ hU hV γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt heqs heqt
    e he hei i hside F hF hMap hInterior hfix hmetric hDir hFlux P hPU hPe hP
  have hgs := smoothMetric_linearized hU p hp γs (gradient us) hγs
    (NonlinearRegularity.gradient_contDiffOn_infty U hU us hus) hγspos hns
  have hJ (x : Space n) (hx : x ∈ U ∩ Ω) : (CalderonN.coordinateJacobian F x).det ≠ 0 :=
    coordinateJacobian_det_ne_zero_of_positive_pullback _ _ F x (hgs.2 x hx.1) (hmetric hx)
  have hFd (x : Space n) (hx : x ∈ U) : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hUt (x : Space n) (hx : x ∈ U) : DifferentiableAt ℝ ut (F x) :=
    (hut.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hMap hx))
  have hMatchGerm (x : Space n) (hx : x ∈ Metric.ball P r ∩ Ω) :
      us =ᶠ[𝓝 x] fun y ↦ ut (F y) := by
    filter_upwards [(Metric.isOpen_ball.inter hΩ).mem_nhds hx] with y hy
    exact hmatch hy
  have hconf (x : Space n) (hx : x ∈ Metric.ball P r ∩ Ω) : ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n) := by
    have hxU := hBU hx.1
    exact background_metric_pullback_conformal hn p hp γs γt us ut F x (hγspos x hxU)
      (hγtpos _ (hMap hxU)) (hns x hxU) (hnt _ (hMap hxU)) (hFd x hxU) (hUt x hxU)
      (hMatchGerm x hx) (hJ x ⟨hxU,hx.2⟩) (hmetric ⟨hxU,hx.2⟩)
  obtain ⟨t,ht,hBt,hId⟩ := interior_conformal_eqOn_id_near_actual_boundary hn Ω
    (Metric.ball P r) hΩ Metric.isOpen_ball e he hei i hside F (hF.mono hBU) hconf
    (fun x hx ↦ hfix ⟨hBU hx.1,hx.2⟩) (fun x hx ↦ hInterior ⟨hBU hx.1,hx.2⟩)
    P (Metric.mem_ball_self hr) hPe hP
  refine ⟨t,ht,hBt.trans hBU,hId,?_,?_⟩
  · intro x hx
    calc
      us x = ut (F x) := hmatch ⟨hBt hx.1,hx.2⟩
      _ = ut x := congrArg ut (hId hx)
  · intro x hx
    have hxU := hBU (hBt hx.1)
    have hxS : x ∈ U ∩ Ω := ⟨hxU,hx.2⟩
    have hIdgerm : F =ᶠ[𝓝 x] id := by
      filter_upwards [(Metric.isOpen_ball.inter hΩ).mem_nhds hx] with y hy
      exact hId hy
    have hDF : fderiv ℝ F x = ContinuousLinearMap.id ℝ (Space n) := by
      have heq : fderiv ℝ F x = fderiv ℝ id x := hIdgerm.fderiv_eq
      simpa only [fderiv_id] using heq
    have hJF : CalderonN.coordinateJacobian F x = 1 := by
      simp only [CalderonN.coordinateJacobian,hDF,CalderonN.coordinateMatrix_id]
    have hchain : gradient us x = (fderiv ℝ F x).adjoint (gradient ut (F x)) :=
      (hMatchGerm x ⟨hBt hx.1,hx.2⟩).gradient_eq.trans
        (Profile.gradient_comp_fderiv_adjoint F ut x (hFd x hxU) (hUt x hxU))
    obtain ⟨scale,hs,hM,hweight⟩ := linearized_metric_pullback_scalar_gauge hn p hp
      γs γt (gradient us) (gradient ut) F x (hγspos x hxU) (hγtpos _ (hMap hxU))
      (hns x hxU) (hnt _ (hMap hxU)) (hJ x hxS) hchain (hmetric hxS)
    rw [hJF,Matrix.transpose_one,mul_one] at hM
    have hdiag := congrArg (fun M : CalderonN.Mat n ↦ M (0 : Fin n) (0 : Fin n)) hM
    have hs2 : (1 : ℝ) = scale ^ 2 := by simpa using hdiag
    have hs1 : scale = 1 := by nlinarith
    simpa [hs1,hId hx] using hweight

end WeightedCalderon.ConductivityMetric
