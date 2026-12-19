module

public import BackgroundMetricHarmonic
public import LocalMetricPullback
public import Proof.CalderonN.ChartUniqueContinuation

/-!
# Actual nonlinear backgrounds match under a local metric isometry

Both backgrounds solve the literal nonlinear compact-test equations. Their
actual constructed metrics and harmonicity, local coordinate covariance and
the proved Carleman unique-continuation theorem give matching on a connected
regular neighborhood from matching on any nonempty open overlap. The true
Jacobian is proved invertible from positive definiteness of the actual
metric pullback. Neither a linearized equation, matching conclusion nor UCP
certificate is assumed. The isometry itself remains an explicit input; this
is the interior matching step, not existence of an isometry or F=Id.
Author: Codex AI. UCP reuse: attributed OpenAICalderon
Carleman proof following Le Rousseau-Lebeau, with all earlier port attribution.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Gradient

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem coordinateJacobian_det_ne_zero_of_positive_pullback
    (gs gt : CalderonN.MetricField n) (F : Space n → Space n) (x : Space n)
    (hgs : (gs x).PosDef) (hmetric : gs x = CalderonN.pullbackMetric gt F x) :
    (CalderonN.coordinateJacobian F x).det ≠ 0 := by
  intro hz
  have hd := congrArg Matrix.det hmetric
  rw [CalderonN.pullbackMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hz, zero_mul, mul_zero] at hd
  exact hgs.det_pos.ne' hd

set_option maxHeartbeats 1500000 in
theorem backgrounds_match_under_metric_isometry_of_open_overlap
    (hn : 2 < n) (p : ℝ) (hp : 1 < p)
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
    (O : Set (Space n)) (hO : IsOpen O) (hOne : O.Nonempty) (hOV : O ⊆ Vs)
    (hknown : EqOn us (ut ∘ F) O) : EqOn us (ut ∘ F) (Vs : Set (Space n)) := by
  have hgs := smoothMetric_linearized Vs.isOpen p hp γs (gradient us) hγs
    (NonlinearRegularity.gradient_contDiffOn_infty (Vs : Set (Space n)) Vs.isOpen us hus) hγspos hns
  have hgt := smoothMetric_linearized Ut.isOpen p hp γt (gradient ut) hγt
    (NonlinearRegularity.gradient_contDiffOn_infty (Ut : Set (Space n)) Ut.isOpen ut hut) hγtpos hnt
  have hHs := background_harmonic_of_nonlinear_weak_equation hn Vs p hp γs us hγs hus hγspos hns heqs
  have hHt := background_harmonic_of_nonlinear_weak_equation hn Ut p hp γt ut hγt hut hγtpos hnt heqt
  have hJ (x : Space n) (hx : x ∈ Vs) : (CalderonN.coordinateJacobian F x).det ≠ 0 :=
    coordinateJacobian_det_ne_zero_of_positive_pullback _ _ F x (hgs.2 x hx) (hmetric hx)
  have hPull := harmonic_pullback_of_contDiffOn Ut.isOpen Vs.isOpen
    (linearizedMetric p γt (gradient ut)) hgt F hF hMap hJ ut hHt
  have hMapped : CalderonN.Harmonic (Vs : Set (Space n)) (linearizedMetric p γs (gradient us)) (ut ∘ F) := by
    refine ⟨hPull.1, fun x hx ↦ ?_⟩
    exact (CalderonN.laplace_congrOn Vs.isOpen hmetric (fun _ _ ↦ rfl) hx).trans (hPull.2 x hx)
  exact CalderonN.harmonic_eqOn_of_eqOn_open Vs.isOpen hconn hO hOne hOV hgs hHs hMapped hknown

end WeightedCalderon.ConductivityMetric
