module

public import ContinuousBoundaryLayerFlux
public import PDE.Spaces.Sobolev.Boundary.Flux.Graph.Topology

/-! A continuous weak flux has zero graph-conormal pairing against every
actual ambient smooth compact boundary test. This is obtained from the
proved boundary layers, dominated convergence and the genuine weighted
collar limit. The nonzero determinant of the actual coordinate equivalence
is cancelled only after the two limits have been identified. No normal
trace, graph integral identity or boundary conclusion is an input.
Author: Codex AI. The retained PDEAtlas graph/collar
proofs are Apache-2.0; Mathlib supplies the integral and filter calculus. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open SobolevSpace.Boundary.Flux.Graph
open scoped ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem integral_graph_conormal_eq_zero_of_continuous_weak_flux
    {m : ℕ} (Ω R : TopologicalSpace.Opens (Space (m+1)))
    (A : Space (m+1) ≃L[ℝ] Space (m+1)) (g : Space m → ℝ)
    (hg : ContDiff ℝ ∞ g) (F : Space (m+1) → Space (m+1)) (hF : Continuous F)
    (hside : ∀ x ∈ R, x ∈ Ω ↔ x ∈ linearEpigraph A g)
    (hweak : ∀ φ : SmoothTest R,
      (∫ x, fderiv ℝ (φ : Space (m+1) → ℝ) x (F x) ∂domainMeasure Ω) = 0)
    (η : SmoothTest R) :
    (∫ y, η (linearGraphParametrization A g y) *
      fderiv ℝ (linearGraphHeight A g) (linearGraphParametrization A g y)
        (F (linearGraphParametrization A g y))) = 0 := by
  let b := linearGraphHeight A g
  have hb : ContDiff ℝ ∞ b := linearGraphHeight_contDiff A hg
  have hsideb : ∀ x ∈ R, x ∈ Ω ↔ 0 < b x := by
    intro x hx
    simpa only [b,linearGraphHeight,linearEpigraph,Set.mem_setOf_eq,sub_pos] using hside x hx
  let f : Space (m+1) → ℝ := fun x ↦ η x * fderiv ℝ b x (F x)
  have hf : Continuous f := η.contDiff.continuous.mul
    ((hb.continuous_fderiv (by simp)).clm_apply hF)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  have hL := tendsto_normalized_graph_transition_integral A hg.continuous hf hfc
  have hR := tendsto_integral_smoothTest_fderiv_boundaryLayer_zero Ω R b hb.continuous η F hF
    (fun x hx ↦ (hsideb x (η.tsupport_subset hx.2)).mp hx.1)
  have heq : (fun h : ℝ ↦ h⁻¹ * ∫ x in {x | b x ∈ Ioo 0 h},
      deriv Real.smoothTransition (b x / h) * f x) =ᶠ[𝓝[>] 0]
      (fun h ↦ ∫ x, boundaryLayerCutoff h (b x) *
        fderiv ℝ (η : Space (m+1) → ℝ) x (F x) ∂domainMeasure Ω) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact normalized_transition_integral_eq_boundary_remainder Ω R b hb F hF hsideb hweak η h hh
  have hz := hR.congr' heq.symm
  have hv := tendsto_nhds_unique hL hz
  have hdet : |A.symm.toLinearMap.det| ≠ 0 :=
    abs_ne_zero.mpr A.symm.toLinearEquiv.isUnit_det'.ne_zero
  exact (mul_eq_zero.mp hv).resolve_left hdet

end WeightedCalderon.WeakProblem
