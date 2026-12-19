module

public import PhysicalBoundaryGauge
public import BoundaryNormalFlux

/-! Actual original Euclidean nonlinear normal-flux version of the
boundary gauge implication. The outward unit normal is constructed from
the genuine flattening-chart height, and its length, orientation and
exact conormal density are proved in BoundaryNormalFlux. Thus original
normal-flux equality supplies the density premise of scalar Cauchy; no
coordinate covariance certificate or background match is assumed.
The true local metric isometry, original Dirichlet equality, regular
smoothness, boundary fixing and interior-side preservation are retained.
All real p>1, including p=n, are retained; this metric branch is n>2.
Author: Codex AI, retaining all pinned attribution.
-/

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

 theorem physical_gauge_eq_near_boundary_of_nonlinear_normal_flux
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
    (hFlux : EqOn (fun x ↦ ⟪flux p (γs x) (gradient us x),actualChartOutwardUnitNormal e i x⟫_ℝ)
      (fun x ↦ ⟪flux p (γt x) (gradient ut x),actualChartOutwardUnitNormal e i x⟫_ℝ)
        (U ∩ e.source ∩ frontier Ω))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r ∩ Ω) ∧
      EqOn us ut (Metric.ball P r ∩ Ω) ∧ EqOn γs γt (Metric.ball P r ∩ Ω) := by
  have hDensity := nonlinear_chart_density_eq_of_actual_normal_flux Ω U e he hei i hside p
    γs γt us ut hFlux
  exact physical_gauge_eq_near_boundary_of_nonlinear_chart_flux hn p hp Ω U V hΩ hU hV
    γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt heqs heqt e he hei i hside F hF
    hMap hInterior hfix hmetric hDir hDensity P hPU hPe hP

end WeightedCalderon.ConductivityMetric
