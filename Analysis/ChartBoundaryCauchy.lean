module

public import FlatCauchyMatch
public import ChartConormalDensity
public import ChartBoundaryGeometry
public import LocalDiffeomorphDerivative

/-!
# Actual curved-side Cauchy matching in a genuine smooth flattening chart

The chart is an actual partial homeomorphism with true smooth forward and
inverse representatives. Its inverse derivative is proved invertible,
actual metric Laplace/conormal pullback identities supply the flat equation
and Cauchy rows, and true inverse identities return the conclusion to a
physical Euclidean ball. Conormal data are literal transformed metric-flux
densities with their full absolute Jacobian, not an operator-covariance
certificate. Constructing such charts from source defining functions and
identifying original nonlinear flux data remain separate applications.
Author: Codex AI; all attributed original calculus,
Piola, germ extension and scalar Cauchy proofs are retained in the imports.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eqOn_near_physical_boundary_of_chart_conormal
    (Ω U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (u v : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hHu : EqOn (CalderonN.laplace g u) 0 (U ∩ Ω))
    (hHv : EqOn (CalderonN.laplace g v) 0 (U ∩ Ω))
    (hDir : EqOn u v (U ∩ frontier Ω))
    (hFlux : EqOn (chartConormalDensity g e.symm u i) (chartConormalDensity g e.symm v i)
      (CalderonPatch.boundaryFace (e.target ∩ e.symm ⁻¹' U) i))
    (P : CalderonN.X n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn u v (Metric.ball P r ∩ Ω) := by
  let V : Set (CalderonN.X n) := e.target ∩ e.symm ⁻¹' U
  let gp := CalderonN.pullbackMetric g e.symm
  have hV : IsOpen V := e.open_target.inter (hU.preimage hei.continuous)
  have hMap : MapsTo e.symm V U := fun _ hx ↦ hx.2
  have hJ (y : CalderonN.X n) (hy : y ∈ V) : (CalderonN.coordinateJacobian e.symm y).det ≠ 0 :=
    openPartial_inverse_coordinateJacobian_det_ne_zero e he hei y hy.1
  have hgp : CalderonN.SmoothMetric V gp :=
    CalderonN.smoothMetric_pullbackMetric hg hei hMap hJ
  have huc : ContDiffOn ℝ ∞ (u ∘ e.symm) V := hu.comp hei.contDiffOn hMap
  have hvc : ContDiffOn ℝ ∞ (v ∘ e.symm) V := hv.comp hei.contDiffOn hMap
  have hPos (y : CalderonN.X n) (hy : y ∈ V ∩ {z | 0 < z i}) : e.symm y ∈ Ω :=
    inverse_chart_positive_mapsTo Ω e i hside ⟨hy.1.1,hy.2⟩
  have hHuc : EqOn (CalderonN.laplace gp (u ∘ e.symm)) 0 (V ∩ {z | 0 < z i}) := by
    intro y hy
    exact (CalderonN.laplace_pullbackMetric hU hg hei hu hy.1.2 (hJ y hy.1)).trans
      (hHu ⟨hy.1.2,hPos y hy⟩)
  have hHvc : EqOn (CalderonN.laplace gp (v ∘ e.symm)) 0 (V ∩ {z | 0 < z i}) := by
    intro y hy
    exact (CalderonN.laplace_pullbackMetric hU hg hei hv hy.1.2 (hJ y hy.1)).trans
      (hHv ⟨hy.1.2,hPos y hy⟩)
  have hDirc : EqOn (u ∘ e.symm) (v ∘ e.symm) (CalderonPatch.boundaryFace V i) := by
    intro y hy
    exact hDir ⟨hy.1.2,inverse_chart_face_mem_frontier Ω e i hside y ⟨hy.1.1,hy.2⟩⟩
  have hFluxc : EqOn (fun y ↦ CalderonN.divergenceFlux gp (u ∘ e.symm) y i)
      (fun y ↦ CalderonN.divergenceFlux gp (v ∘ e.symm) y i) (CalderonPatch.boundaryFace V i) := by
    intro y hy
    have hFd := hei.differentiable (by simp) y
    have hud := (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy.1.2)
    have hvd := (hv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy.1.2)
    calc
      _ = chartConormalDensity g e.symm u i y := divergenceFlux_pullback_eq_chartConormal g e.symm u i y hFd hud (hJ y hy.1)
      _ = chartConormalDensity g e.symm v i y := hFlux hy
      _ = _ := (divergenceFlux_pullback_eq_chartConormal g e.symm v i y hFd hvd (hJ y hy.1)).symm
  have hPV : e P ∈ V := by
    refine ⟨e.map_source hPe,?_⟩
    change e.symm (e P) ∈ U
    rwa [e.left_inv hPe]
  obtain ⟨t,ht,hBV,hEqual⟩ := laplace_eqOn_near_flat_conormal_cauchy V hV gp hgp
    (u ∘ e.symm) (v ∘ e.symm) huc hvc i hHuc hHvc hDirc hFluxc (e P) hPV hPi
  let W : Set (CalderonN.X n) := e.source ∩ e ⁻¹' Metric.ball (e P) t
  have hW : IsOpen W := e.open_source.inter (Metric.isOpen_ball.preimage he.continuous)
  have hPW : P ∈ W := ⟨hPe,Metric.mem_ball_self ht⟩
  have hWU : W ⊆ U := by
    intro x hx
    have hxu : e.symm (e x) ∈ U := (hBV hx.2).2
    rwa [e.left_inv hx.1] at hxu
  obtain ⟨r,hr,hBW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hPW)
  refine ⟨r,hr,hBW.trans hWU,?_⟩
  intro x hx
  have hxW := hBW hx.1
  have hypos : 0 < e x i := (hside x hxW.1).mp hx.2
  have hEqualx := hEqual ⟨hxW.2,hypos⟩
  simpa only [Function.comp_apply,e.left_inv hxW.1] using hEqualx

end WeightedCalderon.ConductivityMetric
