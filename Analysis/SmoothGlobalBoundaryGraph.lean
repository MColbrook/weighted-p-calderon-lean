module

public import GeometricBoundary
public import SourceExtension
public import SupportedSmoothExtension
public import PDE.Spaces.Sobolev.Boundary.Flux.Graph.Topology

/-! An actual original smooth defining-function domain has a boundary patch
represented by a GLOBALLY smooth graph height in genuine linear coordinates.
The original implicit graph is localized with the already proved actual
cutoff equal to one on a neighbourhood, and zero germs prove global
smoothness. No global smooth-graph or coordinate atlas is supplied as a
new hypothesis. Author: Codex AI. Reuses the
attributed original defining-function/PDEAtlas implicit graph theorem,
SourceExtension's Codex/Mathlib/EllipticPDE cutoff proof and local zero gluing. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open Set Filter
open SobolevSpace.Boundary SobolevSpace.Boundary.Flux.Graph SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_global_smooth_eqOn_neighborhood
    {n : ℕ} (O : Set (Space n)) (hO : IsOpen O) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ ∞ f O) (x : Space n) (hx : x ∈ O) :
    ∃ (F : Space n → ℝ) (V : Set (Space n)), ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ EqOn F f V := by
  obtain ⟨χ,V,hχ,hχc,hχO,hV,hxV,hVO,hχone,_⟩ :=
    Extension.exists_cutoff_one_near_compact {x} O isCompact_singleton hO (singleton_subset_iff.mpr hx)
  let F : Space n → ℝ := fun y ↦ χ y * f y
  have hF := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact O (tsupport χ) hO
    hχc hχO F (hχ.contDiffOn.mul hf) (fun y hy ↦ by
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
  refine ⟨F,V,hF.1,hF.2,hV,hxV (mem_singleton x),hVO,?_⟩
  intro y hy
  dsimp only [F]
  rw [hχone hy,one_mul]

 theorem SmoothBoundedDomain.exists_global_smooth_graph_patch
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ (U : TopologicalSpace.Opens (Space (m+1)))
      (A : Space (m+1) ≃L[ℝ] Space (m+1)) (g : Space m → ℝ),
      P ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ x ∈ U, x ∈ D.carrier ↔ x ∈ linearEpigraph A g) ∧ linearGraphHeight A g P = 0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  have hgraph := D.smoothBoundary.hasContDiffGraphBoundary
  unfold HasContDiffGraphBoundary at hgraph
  obtain ⟨e,g,S,hS,hPS,hg,hgP,hlocal⟩ := hgraph P hP
  obtain ⟨G,V,hG,_hGc,hV,hPV,hVS,hGg⟩ :=
    exists_global_smooth_eqOn_neighborhood S hS g hg (e P).1 hPS
  obtain ⟨O,hOsub,hO,hPO⟩ := _root_.mem_nhds_iff.mp hlocal
  let W : Set (Space (m+1)) := O ∩ (fun x ↦ (e x).1) ⁻¹' V
  have hW : IsOpen W := hO.inter (hV.preimage e.continuous.fst)
  have hPW : P ∈ W := ⟨hPO,hPV⟩
  let T := tangentialNormalContinuousLinearEquiv (n := m)
  let A : Space (m+1) ≃L[ℝ] Space (m+1) := e.trans T.symm
  have hsplit (x : Space (m+1)) : splitTangentialNormal (A x) = e x :=
    T.apply_symm_apply (e x)
  have hlast (x : Space (m+1)) : (A x) (Fin.last m) = (e x).2 :=
    congrArg (fun q : Space m × ℝ ↦ q.2) (hsplit x)
  have hside : ∀ x ∈ W, x ∈ D.carrier ↔ x ∈ linearEpigraph A G := by
    intro x hx
    change x ∈ D.carrier ↔ G (splitTangentialNormal (A x)).1 < (A x) (Fin.last m)
    rw [hsplit,hlast,hGg hx.2]
    exact hOsub hx.1
  refine ⟨⟨W,hW⟩,A,G,hPW,hG,hside,?_⟩
  exact (mem_frontier_iff_graphHeight_eq_zero hW A G hG.continuous hside hPW).mp hP

end WeightedCalderon.WeakProblem
