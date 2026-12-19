module

public import PhysicalOriginalBoundaryGauge
public import ConnectedBoundaryWindow

/-! Connected-neighborhood form of the genuine original boundary gauge
implication in manuscript Lemma 6.2. The connected physical interior is
constructed from the genuine chart; it is not an added topological input.
All original nonlinear normal-flux, Dirichlet, metric and regularity data
remain exactly those of the proved physical boundary endpoint.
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

 theorem physical_gauge_eq_on_connected_boundary_neighborhood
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
    ∃ W : Set (Space n), IsOpen W ∧ P ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ Ω) ∧
      EqOn F id (W ∩ Ω) ∧ EqOn us ut (W ∩ Ω) ∧ EqOn γs γt (W ∩ Ω) := by
  obtain ⟨r,hr,hBU,hFid,huEq,hγEq⟩ := physical_gauge_eq_near_boundary_of_nonlinear_normal_flux
    hn p hp Ω U V hΩ hU hV γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt heqs heqt
    e he hei i hside F hF hMap hInterior hfix hmetric hDir hFlux P hPU hPe hP
  obtain ⟨W,hW,hPW,hWB,hConn⟩ := exists_connected_physical_boundary_window Ω (Metric.ball P r)
    Metric.isOpen_ball e he hei i hside P (Metric.mem_ball_self hr) hPe hP
  refine ⟨W,hW,hPW,hWB.trans hBU,hConn,?_,?_,?_⟩
  · exact fun x hx ↦ hFid ⟨hWB hx.1,hx.2⟩
  · exact fun x hx ↦ huEq ⟨hWB hx.1,hx.2⟩
  · exact fun x hx ↦ hγEq ⟨hWB hx.1,hx.2⟩

end WeightedCalderon.ConductivityMetric
