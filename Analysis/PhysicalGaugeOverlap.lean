module

public import ClosureConformalGauge
public import BackgroundIsometryMatch

/-!
# The physical gauge lemma: genuine interior-overlap case

A true local isometry of the metrics constructed from actual nonlinear
backgrounds, equal to the identity on an open overlap where the backgrounds
agree, is forced to be the identity near any regular closure point of that
overlap. The backgrounds and positive weights there actually coincide.
All harmonicity, conformality, scalar factors, segment tensors, Piola
identities and scalar unique continuation are proved in the imported chain.
The local isometry itself remains an input. This is the overlap alternative
of manuscript Lemma 6.2 (lem:physical-gauge-identity), not its boundary Cauchy-data alternative or existence
of the isometry. Author: Codex AI; all earlier
Mathlib/PDEAtlas/OpenAICalderon attribution is retained.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2500000 in
theorem physical_gauge_eq_near_open_overlap (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (Vs Ut : TopologicalSpace.Opens (Space n)) (hconn : IsConnected (Vs : Set (Space n)))
    (γs γt us ut : Space n → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs (Vs : Set (Space n)))
    (hγt : ContDiffOn ℝ ∞ γt (Ut : Set (Space n)))
    (hus : ContDiffOn ℝ ∞ us (Vs : Set (Space n)))
    (hut : ContDiffOn ℝ ∞ ut (Ut : Set (Space n)))
    (hγspos : ∀ x ∈ Vs, 0 < γs x) (hγtpos : ∀ x ∈ Ut, 0 < γt x)
    (hns : ∀ x ∈ Vs, gradient us x ≠ 0) (hnt : ∀ x ∈ Ut, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest Vs,
      (∫ x : Space n, ⟪flux p (γs x) (gradient us x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest Ut,
      (∫ x : Space n, ⟪flux p (γt x) (gradient ut x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F (Vs : Set (Space n)))
    (hMap : MapsTo F (Vs : Set (Space n)) (Ut : Set (Space n)))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F) (Vs : Set (Space n)))
    (O : Set (Space n)) (hO : IsOpen O) (hOV : O ⊆ Vs)
    (hFknown : EqOn F id O) (huknown : EqOn us ut O)
    (P : Space n) (hPV : P ∈ Vs) (hPO : P ∈ closure O) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ Vs ∧ EqOn F id (Metric.ball P r) ∧
      EqOn us ut (Metric.ball P r) ∧ EqOn γs γt (Metric.ball P r) := by
  have hOne : O.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,closure_empty] at hPO
    exact hPO
  have hknown : EqOn us (ut ∘ F) O := by
    intro x hx
    rw [Function.comp_apply,hFknown hx]
    exact huknown hx
  have hmatch := backgrounds_match_under_metric_isometry_of_open_overlap hn p hp Vs Ut hconn
    γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt heqs heqt F hF hMap hmetric
    O hO hOne hOV hknown
  have hgs := smoothMetric_linearized Vs.isOpen p hp γs (gradient us) hγs
    (NonlinearRegularity.gradient_contDiffOn_infty (Vs : Set (Space n)) Vs.isOpen us hus) hγspos hns
  have hJ (x : Space n) (hx : x ∈ Vs) : (CalderonN.coordinateJacobian F x).det ≠ 0 :=
    coordinateJacobian_det_ne_zero_of_positive_pullback _ _ F x (hgs.2 x hx) (hmetric hx)
  have hmatchGerm (x : Space n) (hx : x ∈ Vs) : us =ᶠ[𝓝 x] fun y ↦ ut (F y) := by
    filter_upwards [Vs.isOpen.mem_nhds hx] with y hy
    exact hmatch hy
  have hFd (x : Space n) (hx : x ∈ Vs) : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by simp)).differentiableAt (Vs.isOpen.mem_nhds hx)
  have hutd (x : Space n) (hx : x ∈ Vs) : DifferentiableAt ℝ ut (F x) :=
    (hut.differentiableOn (by simp)).differentiableAt (Ut.isOpen.mem_nhds (hMap hx))
  have hconf (x : Space n) (hx : x ∈ Vs) : ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n) :=
    background_metric_pullback_conformal hn p hp γs γt us ut F x (hγspos x hx)
      (hγtpos _ (hMap hx)) (hns x hx) (hnt _ (hMap hx)) (hFd x hx) (hutd x hx)
      (hmatchGerm x hx) (hJ x hx) (hmetric hx)
  obtain ⟨r,hr,hBV,hId⟩ := conformal_eqOn_id_near_closure_of_open_overlap hn
    (Vs : Set (Space n)) Vs.isOpen F hF hconf O hO hFknown P hPV hPO
  refine ⟨r,hr,hBV,hId,?_,?_⟩
  · intro x hx
    calc
      us x = ut (F x) := hmatch (hBV hx)
      _ = ut x := congrArg ut (hId hx)
  · intro x hx
    have hxV := hBV hx
    have hIdgerm : F =ᶠ[𝓝 x] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hId hy
    have hDF : fderiv ℝ F x = ContinuousLinearMap.id ℝ (Space n) := by
      have heq : fderiv ℝ F x = fderiv ℝ id x := hIdgerm.fderiv_eq
      simpa only [fderiv_id] using heq
    have hJF : CalderonN.coordinateJacobian F x = 1 := by
      simp only [CalderonN.coordinateJacobian,hDF,CalderonN.coordinateMatrix_id]
    have hchain : gradient us x = (fderiv ℝ F x).adjoint (gradient ut (F x)) :=
      (hmatchGerm x hxV).gradient_eq.trans (Profile.gradient_comp_fderiv_adjoint F ut x (hFd x hxV) (hutd x hxV))
    obtain ⟨scale,hs,hM,hweight⟩ := linearized_metric_pullback_scalar_gauge hn p hp
      γs γt (gradient us) (gradient ut) F x (hγspos x hxV) (hγtpos _ (hMap hxV))
      (hns x hxV) (hnt _ (hMap hxV)) (hJ x hxV) hchain (hmetric hxV)
    rw [hJF,Matrix.transpose_one,mul_one] at hM
    have hdiag := congrArg (fun M : CalderonN.Mat n ↦ M (0 : Fin n) (0 : Fin n)) hM
    have hs2 : (1 : ℝ) = scale ^ 2 := by simpa using hdiag
    have hs1 : scale = 1 := by nlinarith
    simpa [hs1,hId hx] using hweight

end WeightedCalderon.ConductivityMetric
