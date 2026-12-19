module

public import PhysicalConnectedBoundaryGauge
public import OriginalBoundaryNormal

/-! Connected original-boundary gauge elimination with the genuine intrinsic
outward normal and actual smooth bounded domain. The operational C1 atlas
is constructed from the manuscript domain; its normal is identified with
the actual smooth chart normal by the proved defining-function theorem.
No atlas, normal-identification or boundary-data covariance certificate is
an extra hypothesis. This endpoint retains the actual isometry and actual
original nonlinear Cauchy data of manuscript Lemma6.2; deriving those from
weak DN/Green measurements remains a separate source obligation.
Author: Codex AI, retaining all pinned attribution. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {m : ℕ}

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual original nonlinear outward-normal flux, with the intrinsic
normal of the atlas proved to exist from the source smooth domain. -/
 def originalNonlinearNormalFlux (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ u : Space (m+1) → ℝ) : Space (m+1) → ℝ :=
  letI := D.geometricAtlas
  SobolevSpace.Trace.C1.normalFlux (Ω := (D.carrier : Set (Space (m+1))))
    (fun x ↦ flux p (γ x) (gradient u x))

 theorem originalNonlinearNormalFlux_eq_chart
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (γ u : Space (m+1) → ℝ)
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin (m+1))
    (hside : ∀ x ∈ e.source, x ∈ D.carrier ↔ 0 < e x i)
    (x : Space (m+1)) (hxe : x ∈ e.source)
    (hxb : x ∈ frontier (D.carrier : Set (Space (m+1)))) :
    originalNonlinearNormalFlux D p γ u x =
      ⟪flux p (γ x) (gradient u x),actualChartOutwardUnitNormal e i x⟫_ℝ := by
  letI := D.geometricAtlas
  exact original_normalFlux_eq_chart e he hei i hside x hxe hxb
    (fun y ↦ flux p (γ y) (gradient u y))

 theorem physical_gauge_eq_on_connected_boundary_neighborhood_intrinsic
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
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin (m+1))
    (hside : ∀ x ∈ e.source, x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < e x i)
    (F : Space (m+1) → Space (m+1)) (hF : ContDiffOn ℝ ∞ F U) (hMap : MapsTo F U V)
    (hInterior : MapsTo F (U ∩ (D.carrier : Set (Space (m+1)))) (D.carrier : Set (Space (m+1)))) (hfix : EqOn F id (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F) (U ∩ (D.carrier : Set (Space (m+1)))))
    (hDir : EqOn us ut (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hFlux : EqOn (originalNonlinearNormalFlux D p γs us)
      (originalNonlinearNormalFlux D p γt ut) (U ∩ e.source ∩ frontier (D.carrier : Set (Space (m+1)))))
    (P : Space (m+1)) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ (D.carrier : Set (Space (m+1)))) ∧
      EqOn F id (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn us ut (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn γs γt (W ∩ (D.carrier : Set (Space (m+1)))) := by
  have hFluxChart : EqOn
      (fun x ↦ ⟪flux p (γs x) (gradient us x),actualChartOutwardUnitNormal e i x⟫_ℝ)
      (fun x ↦ ⟪flux p (γt x) (gradient ut x),actualChartOutwardUnitNormal e i x⟫_ℝ)
        (U ∩ e.source ∩ frontier (D.carrier : Set (Space (m+1)))) := by
    intro x hx
    calc
      _ = originalNonlinearNormalFlux D p γs us x :=
        (originalNonlinearNormalFlux_eq_chart D p γs us e he hei i hside x hx.1.2 hx.2).symm
      _ = originalNonlinearNormalFlux D p γt ut x := hFlux hx
      _ = _ := originalNonlinearNormalFlux_eq_chart D p γt ut e he hei i hside x hx.1.2 hx.2
  exact physical_gauge_eq_on_connected_boundary_neighborhood hn p hp
    (D.carrier : Set (Space (m+1))) U V D.carrier.isOpen hU hV γs γt us ut hγs hγt hus hut
    hγspos hγtpos hns hnt heqs heqt e he hei i hside F hF hMap hInterior hfix hmetric
    hDir hFluxChart P hPU hPe hP

end WeightedCalderon.ConductivityMetric
