module

public import BoundaryChartDerivative

/-! True scalar tangential derivative equality from actual boundary value
agreement in a genuine flattening chart. Differentiability is only WITHIN
the actual closed domain; no conformal map, normal-flux equality or ambient
C1 extension is required. Genuine chart-face curves stay on the original
boundary, so the pinned within-chain rule applies directly. Noncriticality
transfers if one displayed actual tangential derivative is nonzero.
This does not infer a tangential direction from full-gradient nonvanishing
or prove arbitrary nonlinear boundary C1 regularity.
Author: Codex AI. Adapts the attributed actual
chart-curve proof in BoundaryChartDerivative and reuses pinned Mathlib
within-chain rules and inner-product duality. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology Gradient

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} [NeZero n]

 theorem actual_boundary_tangential_derivative_eq
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (u v : Space n → ℝ) (htrace : EqOn u v (U ∩ frontier Ω))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0)
    (Du Dv : Space n →L[ℝ] ℝ)
    (hu : HasFDerivWithinAt u Du (closure Ω) P)
    (hv : HasFDerivWithinAt v Dv (closure Ω) P)
    (z : Space n) (hz : (fderiv ℝ e P z) i = 0) : Du z = Dv z := by
  let De := fderiv ℝ e P
  let Di := fderiv ℝ e.symm (e P)
  have hDL (w : Space n) : Di (De w) = w :=
    congrArg (fun L : Space n →L[ℝ] Space n ↦ L w)
      (openPartial_fderiv_inverse_product e he hei P hPe)
  let line : ℝ → Space n := fun t ↦ e P + t • De z
  let c : ℝ → Space n := fun t ↦ e.symm (line t)
  have hline : HasDerivAt line (De z) 0 := by
    simpa only [id_eq,one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (De z)).const_add (e P)
  have hline0 : line 0 = e P := by simp [line]
  have hc0 : c 0 = P := by simp [c,line,e.left_inv hPe]
  have hc : HasDerivAt c z 0 := by
    have hDI : HasFDerivAt e.symm Di (line 0) := by
      simpa only [hline0,Di] using (hei.differentiable (by simp) (e P)).hasFDerivAt
    have hh := hDI.comp_hasDerivAt 0 hline
    change HasDerivAt c (Di (De z)) 0 at hh
    rwa [hDL] at hh
  have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ e.target :=
    hline.continuousAt.eventually_mem
      (hline0.symm ▸ e.open_target.mem_nhds (e.map_source hPe))
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc.continuousAt.eventually_mem (hc0.symm ▸ hU.mem_nhds hPU)
  have hboundary : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U ∩ frontier Ω := by
    filter_upwards [htarget,hnear] with t htt htu
    refine ⟨htu,inverse_chart_face_mem_frontier Ω e i hside (line t) ⟨htt,?_⟩⟩
    change (e P + t • De z) i = 0
    change (De z) i = 0 at hz
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hPi,hz,mul_zero,add_zero]
  have hclosed : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ closure Ω :=
    hboundary.mono (fun _ ht ↦ frontier_subset_closure ht.2)
  have heq : (fun t ↦ u (c t)) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ v (c t)) :=
    hboundary.mono (fun _ ht ↦ htrace ht)
  have hucomp : HasDerivAt (fun t ↦ u (c t)) (Du z) 0 :=
    hu.comp_hasDerivAt_of_eq 0 hc hclosed hc0.symm
  have hvcomp : HasDerivAt (fun t ↦ v (c t)) (Dv z) 0 :=
    hv.comp_hasDerivAt_of_eq 0 hc hclosed hc0.symm
  exact (hucomp.congr_of_eventuallyEq heq.symm).unique hvcomp

 theorem actual_boundary_tangential_gradient_eq
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (u v : Space n → ℝ) (htrace : EqOn u v (U ∩ frontier Ω))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0)
    (a b : Space n)
    (hu : HasFDerivWithinAt u ((InnerProductSpace.toDual ℝ (Space n)) a) (closure Ω) P)
    (hv : HasFDerivWithinAt v ((InnerProductSpace.toDual ℝ (Space n)) b) (closure Ω) P)
    (z : Space n) (hz : (fderiv ℝ e P z) i = 0) : ⟪a,z⟫_ℝ = ⟪b,z⟫_ℝ := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    actual_boundary_tangential_derivative_eq Ω U hU e he hei i hside u v htrace P hPU hPe hPi
      ((InnerProductSpace.toDual ℝ (Space n)) a) ((InnerProductSpace.toDual ℝ (Space n)) b) hu hv z hz

 theorem actual_boundary_tangential_noncritical
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (u v : Space n → ℝ) (htrace : EqOn u v (U ∩ frontier Ω))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0)
    (a b : Space n)
    (hu : HasFDerivWithinAt u ((InnerProductSpace.toDual ℝ (Space n)) a) (closure Ω) P)
    (hv : HasFDerivWithinAt v ((InnerProductSpace.toDual ℝ (Space n)) b) (closure Ω) P)
    (z : Space n) (hz : (fderiv ℝ e P z) i = 0) (hanz : ⟪a,z⟫_ℝ ≠ 0) : b ≠ 0 := by
  have heq := actual_boundary_tangential_gradient_eq Ω U hU e he hei i hside u v htrace
    P hPU hPe hPi a b hu hv z hz
  intro hb
  apply hanz
  simpa only [hb,inner_zero_left] using heq

end WeightedCalderon.ConductivityMetric
