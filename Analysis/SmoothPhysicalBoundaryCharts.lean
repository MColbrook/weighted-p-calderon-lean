module

public import GeometricBoundary
public import LocalDiffeomorphDerivative

/-!
# Actual smooth flattening charts from the source defining-function boundary

The manuscript's genuine local smooth defining functions give a constructed
partial coordinate homeomorphism with globally smooth forward/inverse
representatives. The actual domain becomes a positive half-space, the true
boundary point maps to the flat face, and both actual Jacobian determinants
are proved nonzero from the inverse identities. No chart or inverse-
derivative certificate is a domain field. Author: Codex AI
Codex AI. Reuses the attributed PDEAtlas implicit-function,
graph-flattening and compact germ-extension proofs, rechecked in Lean4.35.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
theorem exists_smooth_flattening_chart_of_source_boundary {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space (n+1))) (hΩ : WeakProblem.HasSmoothBoundary Ω)
    (P : Space (n+1)) (hP : P ∈ frontier (Ω : Set (Space (n+1)))) :
    ∃ e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)),
      P ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ y ∈ e.source, y ∈ Ω ↔ 0 < e y (Fin.last n)) ∧
      e P (Fin.last n) = 0 ∧
      (∀ y ∈ e.source, (CalderonN.coordinateJacobian e y).det ≠ 0) ∧
      (∀ y ∈ e.target, (CalderonN.coordinateJacobian e.symm y).det ≠ 0) := by
  let : Fact (0 < n+1) := ⟨by omega⟩
  have hgraph : SobolevSpace.Boundary.HasContDiffGraphBoundary (⊤ : ℕ∞)
      (Ω : Set (Space (n+1))) := hΩ.hasContDiffGraphBoundary
  obtain ⟨e,hPe,he,hei,_,_,hside⟩ := hgraph.global_flattening_charts (by simp) P hP
  have heInf : ContDiff ℝ ∞ e := he
  have heiInf : ContDiff ℝ ∞ e.symm := hei
  have hi : PDE.Common.lastIndex (n := n+1) = Fin.last n := by
    apply Fin.ext
    simp [PDE.Common.lastIndex,Fin.last]
  have hside' (y : Space (n+1)) (hy : y ∈ e.source) :
      y ∈ Ω ↔ 0 < e y (Fin.last n) := by
    constructor
    · intro hyΩ
      have hh := (hside y hy).mp hyΩ
      change 0 < e y (PDE.Common.lastIndex (n := n+1)) at hh
      simpa only [hi] using hh
    · intro hypos
      apply (hside y hy).mpr
      change 0 < e y (PDE.Common.lastIndex (n := n+1))
      simpa only [hi] using hypos
  have hnear : ∀ᶠ y in 𝓝 P, y ∈ Ω ↔ 0 < e y (Fin.last n) := by
    filter_upwards [e.open_source.mem_nhds hPe] with y hy
    exact hside' y hy
  have hc : ContinuousAt (fun y : Space (n+1) ↦ e y (Fin.last n)) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous.comp heInf.continuous).continuousAt
  have hcl : P ∈ closure (Ω : Set (Space (n+1))) ∩ closure (Ω : Set (Space (n+1)))ᶜ := by
    rwa [← frontier_eq_closure_inter_closure]
  have hle : e P (Fin.last n) ≤ 0 := le_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.2).and_eventually hnear).mono (fun y hy ↦
      le_of_not_gt (fun h ↦ hy.1 (hy.2.mpr h))))
  have hge : 0 ≤ e P (Fin.last n) := ge_of_tendsto_of_frequently hc
    (((mem_closure_iff_frequently.mp hcl.1).and_eventually hnear).mono (fun y hy ↦
      (hy.2.mp hy.1).le))
  exact ⟨e,hPe,heInf,heiInf,hside',le_antisymm hle hge,
    fun y hy ↦ openPartial_coordinateJacobian_det_ne_zero e heInf heiInf y hy,
    fun y hy ↦ openPartial_inverse_coordinateJacobian_det_ne_zero e heInf heiInf y hy⟩

end WeightedCalderon.ConductivityMetric
