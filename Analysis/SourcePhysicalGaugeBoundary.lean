module
public import IntrinsicBoundaryGauge
public import SmoothPhysicalBoundaryCharts
/-! Source boundary alternative of manuscript Lemma6.2, with the actual
smooth flattening chart constructed from the true source domain. Actual
physical isometry, regular backgrounds, side/fixing and original nonlinear
Cauchy data remain the SOURCE LEMMA hypotheses. This does not construct that
isometry from an abstract exterior collar or replace weak-DN initialization.
Codex AI; reuse the separately reviewed actual intrinsic-normal,
physical gauge and pinned PDEAtlas source chart proofs with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_gauge_identity_boundary_of_source_cauchy_data
    (hn : 2 < m+1) (p : ℝ) (hp : 1 < p)
    (D : SmoothBoundedDomain (m+1)) (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (γs γt us ut : Space (m+1) → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs U) (hγt : ContDiffOn ℝ ∞ γt V)
    (hus : ContDiffOn ℝ ∞ us U) (hut : ContDiffOn ℝ ∞ ut V)
    (hγspos : ∀ x ∈ U, 0 < γs x) (hγtpos : ∀ x ∈ V, 0 < γt x)
    (hns : ∀ x ∈ U, gradient us x ≠ 0) (hnt : ∀ x ∈ V, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest ⟨U ∩ (D.carrier : Set (Space (m+1))),hU.inter D.carrier.isOpen⟩,
      (∫ x : Space (m+1), ⟪flux p (γs x) (gradient us x), gradient (φ : Space (m+1) → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest ⟨V ∩ (D.carrier : Set (Space (m+1))),hV.inter D.carrier.isOpen⟩,
      (∫ x : Space (m+1), ⟪flux p (γt x) (gradient ut x), gradient (φ : Space (m+1) → ℝ) x⟫_ℝ) = 0)
    (F : Space (m+1) → Space (m+1)) (hF : ContDiffOn ℝ ∞ F U) (hMap : MapsTo F U V)
    (hInterior : MapsTo F (U ∩ (D.carrier : Set (Space (m+1)))) (D.carrier : Set (Space (m+1)))) (hfix : EqOn F id (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F) (U ∩ (D.carrier : Set (Space (m+1)))))
    (hDir : EqOn us ut (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hFlux : EqOn (originalNonlinearNormalFlux D p γs us)
      (originalNonlinearNormalFlux D p γt ut) (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (P : Space (m+1)) (hPU : P ∈ U) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ (D.carrier : Set (Space (m+1)))) ∧
      EqOn F id (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn us ut (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn γs γt (W ∩ (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨e,hPe,he,hei,hside,_hFace,_hJ,_hJi⟩ :=
    exists_smooth_flattening_chart_of_source_boundary D.carrier D.smoothBoundary P hP
  have hFluxLocal : EqOn (originalNonlinearNormalFlux D p γs us)
      (originalNonlinearNormalFlux D p γt ut)
      (U ∩ e.source ∩ frontier (D.carrier : Set (Space (m+1)))) := by
    intro x hx
    exact hFlux ⟨hx.1.1,hx.2⟩
  exact physical_gauge_eq_on_connected_boundary_neighborhood_intrinsic hn p hp
    D U V hU hV γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt heqs heqt
    e he hei (Fin.last m) hside F hF hMap hInterior hfix hmetric hDir hFluxLocal
    P hPU hPe hP

end WeightedCalderon.ConductivityMetric
end
