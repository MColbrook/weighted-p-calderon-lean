module
public import GeometricBoundary
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphBoundary
public import PDE.Analysis.Calculus.LocalExtension
/-!
Global homeomorphism retained before restricting a smooth boundary graph chart.
Adapted from PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258,
PDE/Spaces/Sobolev/Boundary/Atlas/Geometric/GraphBoundary.lean,
exists_contDiff_flattening_chart_of_local_graph.
The genuine triangular global inverse is retained, and the boundary point's
normal coordinate is proved zero. New adaptation: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundaryGeometry
open Filter Metric Set SobolevSpace.Boundary
open SobolevSpace.Extension.GraphChart
open SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_global_smooth_graph_homeomorph
    {m : ℕ} {Ω : Set (Space (m+1))} {P : Space (m+1)}
    (A : Space (m+1) ≃L[ℝ] (Space m×ℝ))
    {g : Space m→ℝ} {s : Set (Space m)}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s)
    (hs : IsOpen s) (hPs : (A P).1 ∈ s)
    (hValue : (A P).2=g (A P).1)
    (hSide : ∀ᶠ y in 𝓝 P, y ∈ Ω ↔ g (A y).1 < (A y).2) :
    ∃ e : Space (m+1) ≃ₜ Space (m+1),
      ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm ∧
      e P (Fin.last m)=0 ∧
      ∀ᶠ y in 𝓝 P,y ∈ Ω ↔ e y ∈ SobolevSpace.HalfSpace.upper (m+1) := by
  letI : Fact (0 < m + 1) := ⟨by omega⟩
  obtain ⟨G,hG,_hGc,heq⟩ :=
    hg.exists_contDiff_compactSupport_eventuallyEq hs hPs
  have hπ : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space (m+1) => (splitTangentialNormal z).1) :=
    tangentialNormalContinuousLinearEquiv.contDiff.fst
  let B := A.trans tangentialNormalContinuousLinearEquiv.symm
  let height : Space (m+1)→ℝ := fun z => -G (splitTangentialNormal z).1
  have hHeight : ContDiff ℝ (⊤ : ℕ∞) height := (hG.comp hπ).neg
  let e := B.toHomeomorph.trans
    (negativeHomeomorph (m+1) height (hHeight.of_le (by simp)))
  have he : ContDiff ℝ (⊤ : ℕ∞) e :=
    (negativeMap_contDiff (m+1) (⊤ : ℕ∞) hHeight).comp B.contDiff
  have he' : ContDiff ℝ (⊤ : ℕ∞) e.symm :=
    B.symm.contDiff.comp (negativeMapInverse_contDiff (m+1) (⊤ : ℕ∞) hHeight)
  have hGP : g (A P).1=G (A P).1 := heq.eq_of_nhds
  have hLast : PDE.Common.lastIndex (n:=m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hNormal : e P (Fin.last m)=0 := by
    change negativeMap (m+1) height (B P) (Fin.last m)=0
    rw [←hLast,negativeMap_apply_normal,hLast]
    change -G (splitTangentialNormal
      (SobolevSpace.HalfSpace.boundaryProjection (m+1) (B P))).1+
        (splitTangentialNormal (B P)).2=0
    simp only [splitTangentialNormal_fst_boundaryProjection,B,
      ContinuousLinearEquiv.trans_apply,tangentialNormalContinuousLinearEquiv_symm_apply,
      split_joinTangentialNormal]
    rw [←hGP,hValue]
    ring
  refine ⟨e,he,he',hNormal,?_⟩
  have hagree := heq.comp_tendsto A.continuous.continuousAt.fst
  filter_upwards [hSide,hagree] with y hyside hyagree
  change g (A y).1=G (A y).1 at hyagree
  rw [hyside]
  change g (A y).1<(A y).2 ↔
    negativeMap (m+1) height (B y) ∈ SobolevSpace.HalfSpace.upper (m+1)
  rw [negativeMap_mem_upper_iff]
  change g (A y).1<(A y).2 ↔
    -(splitTangentialNormal (B y)).2<
      height (SobolevSpace.HalfSpace.boundaryProjection (m+1) (B y))
  simp only [height,splitTangentialNormal_fst_boundaryProjection,B,
    ContinuousLinearEquiv.trans_apply,tangentialNormalContinuousLinearEquiv_symm_apply,
    split_joinTangentialNormal]
  rw [hyagree]
  exact neg_lt_neg_iff.symm

end WeightedCalderon.BoundaryGeometry
end
