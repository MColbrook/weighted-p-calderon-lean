module
public import CompactSmoothScalarGermAssembly
public import PhysicalChartScalarAmbientExtension
public import SmoothPhysicalBoundaryCharts
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic
/-! Genuine relative boundary smoothness gives ONE compact ambient smooth scalar
near an entire compact boundary patch, and hence near the ENTIRE frontier of
the actual smooth bounded source domain. True defining-function charts are
CONSTRUCTED; they are restricted to the actual regularity window without
changing either total coordinate function. No supplied atlas, jet support,
finite-order extension choices or local scalar-extension certificate is used.
Reuse attributed true chart, local smooth-jet and compact-germ assembly proofs.
Codex AI. This does not derive relative infinity regularity for a PDE. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Metric TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_ambient_smooth_scalar_near_compact_frontier
    {m : ℕ} (Ω : Opens (Space (m+1))) (hΩ : HasSmoothBoundary Ω)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKfrontier : K⊆frontier (Ω : Set (Space (m+1))))
    (O : Set (Space (m+1))) (hO : IsOpen O) (hKO : K⊆O)
    (f : Space (m+1) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (closure (Ω : Set (Space (m+1)))∩O)) :
    ∃ V : Set (Space (m+1)),IsOpen V ∧ K⊆V ∧ V⊆O ∧
      ∃ F : Space (m+1) → ℝ,
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F⊆O ∧
        EqOn F f (closure (Ω : Set (Space (m+1)))∩V) := by
  have hLocal (x : Space (m+1)) (hx : x∈K) :
      ∃ U : Set (Space (m+1)),IsOpen U ∧ x∈U ∧
        ∃ g : Space (m+1) → ℝ,ContDiffOn ℝ ∞ g U ∧
          EqOn g f (closure (Ω : Set (Space (m+1)))∩U) := by
    obtain ⟨e,hxe,he,hei,hSide,_hZero,_hDet,_hInvDet⟩ :=
      exists_smooth_flattening_chart_of_source_boundary Ω hΩ x (hKfrontier hx)
    let eO := e.restrOpen O hO
    have hSideO : ∀ y∈eO.source,y∈Ω↔0<eO y (Fin.last m) :=
      fun y hy => hSide y hy.1
    have hfO : ContDiffOn ℝ ∞ f (closure (Ω : Set (Space (m+1)))∩eO.source) :=
      hf.mono (fun _ hy => ⟨hy.1,hy.2.2⟩)
    obtain ⟨V,hV,hxV,_hVs,F,hF,_hFc,_hFs,hEq⟩ :=
      exists_actual_physical_chart_compact_smooth_scalar_extension
        (Ω : Set (Space (m+1))) eO he hei hSideO {x} isCompact_singleton
        (singleton_subset_iff.mpr ⟨hxe,hKO hx⟩) f hfO
    exact ⟨V,hV,hxV (by simp),F,hF.contDiffOn,fun _ hy => hEq ⟨hy.2,hy.1⟩⟩
  exact exists_compact_smooth_scalar_extension_of_local_germs
    K O (closure (Ω : Set (Space (m+1)))) hK hO hKO f hLocal

theorem exists_ambient_smooth_scalar_near_entire_frontier
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hFrontierO : frontier (D.carrier : Set (Space (m+1)))⊆O)
    (f : Space (m+1) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (closure (D.carrier : Set (Space (m+1)))∩O)) :
    ∃ V : Set (Space (m+1)),
      IsOpen V ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧ V⊆O ∧
      ∃ F : Space (m+1) → ℝ,
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F⊆O ∧
        EqOn F f (closure (D.carrier : Set (Space (m+1)))∩V) := by
  have hCompact : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  exact exists_ambient_smooth_scalar_near_compact_frontier D.carrier D.smoothBoundary
    (frontier (D.carrier : Set (Space (m+1)))) hCompact (Subset.refl _)
    O hO hFrontierO f hf

end WeightedCalderon.InterfaceGluing
