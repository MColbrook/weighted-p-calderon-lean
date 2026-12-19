module

public import BoundaryConformalFirstJet
public import Mathlib.Analysis.Convex.Topology

/-! True connected physical interior neighborhoods of a smooth boundary
point. A small chart ball is intersected with the actual positive side;
its inverse image has connected nonempty interior by genuine convexity
and continuity. The physical neighborhood can be chosen inside any given
open neighborhood, so local equality on a ball has the connected scope
required by manuscript Lemma 6.2. No connectedness certificate is supplied.
Author: Codex AI. Reuses pinned Mathlib convexity,
continuous images and closure; the actual chart is the attributed source
flattening chart. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_connected_physical_boundary_window
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω) :
    ∃ W : Set (Space n), IsOpen W ∧ P ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ Ω) := by
  let V := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.open_target.inter (hU.preimage hei.continuous)
  have hPV : e P ∈ V := ⟨e.map_source hPe,by change e.symm (e P) ∈ U; rwa [e.left_inv hPe]⟩
  obtain ⟨r,hr,hBV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hPV)
  let W := e.source ∩ e ⁻¹' Metric.ball (e P) r
  have hW : IsOpen W := e.open_source.inter (Metric.isOpen_ball.preimage he.continuous)
  have hPW : P ∈ W := by
    change P ∈ e.source ∧ e P ∈ Metric.ball (e P) r
    refine ⟨hPe,?_⟩
    exact Metric.mem_ball_self hr
  have hWU : W ⊆ U := by
    intro x hx
    have hh := (hBV hx.2).2
    change e.symm (e x) ∈ U at hh
    rwa [e.left_inv hx.1] at hh
  let B := Metric.ball (e P) r ∩ {y : Space n | 0 < y i}
  have hB : Convex ℝ B := (convex_ball (e P) r).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
  have hImage : W ∩ Ω = e.symm '' B := by
    ext x
    constructor
    · intro hx
      refine ⟨e x,⟨hx.1.2,(hside x hx.1.1).mp hx.2⟩,e.left_inv hx.1.1⟩
    · rintro ⟨y,hy,rfl⟩
      have hyT := (hBV hy.1).1
      refine ⟨⟨e.map_target hyT,?_⟩,?_⟩
      · change e (e.symm y) ∈ Metric.ball (e P) r
        rw [e.right_inv hyT]
        exact hy.1
      · apply (hside (e.symm y) (e.map_target hyT)).mpr
        rw [e.right_inv hyT]
        exact hy.2
  have hPre : IsPreconnected (W ∩ Ω) := by
    rw [hImage]
    exact hB.isPreconnected.image e.symm hei.continuous.continuousOn
  have hf : ∃ᶠ x in 𝓝 P, x ∈ Ω ∧ x ∈ W :=
    (mem_closure_iff_frequently.mp hP.1).and_eventually (hW.mem_nhds hPW)
  obtain ⟨x,hxΩ,hxW⟩ := hf.exists
  exact ⟨W,hW,hPW,hWU,⟨⟨x,hxW,hxΩ⟩,hPre⟩⟩

end WeightedCalderon.ConductivityMetric
