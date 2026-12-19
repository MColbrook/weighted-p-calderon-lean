module
public import RelativeSmoothBoundaryScalarAmbientExtension

/-! ONE compact global smooth scalar agrees on the ENTIRE domain closure.
Actual relative smoothness and the source defining-function boundary construct
the boundary germs. Interior germs are the original smooth function on the
actual open domain. The already proved compact-germ assembly constructs the
single extension and its prescribed open support room.
Codex AI, reusing the attributed compact-germ and
actual boundary-chart extension proofs of Codex AI and pinned Mathlib. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_ambient_smooth_scalar_on_entire_closure
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1))) ⊆ O)
    (f : Space (m+1) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (closure (D.carrier : Set (Space (m+1))))) :
    ∃ F : Space (m+1) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ O ∧ EqOn F f (closure (D.carrier : Set (Space (m+1)))) := by
  have hK : IsCompact (closure (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure
  obtain ⟨V,hV,hFrontierV,_,g,hg,_,_,hgf⟩ :=
    exists_ambient_smooth_scalar_near_entire_frontier D O hO
      (frontier_subset_closure.trans hClosureO) f (hf.mono inter_subset_left)
  have hLocal (x : Space (m+1)) (hx : x ∈ closure (D.carrier : Set (Space (m+1)))) :
      ∃ U : Set (Space (m+1)), IsOpen U ∧ x∈U ∧
        ∃ h : Space (m+1) → ℝ, ContDiffOn ℝ ∞ h U ∧
          EqOn h f (closure (D.carrier : Set (Space (m+1)))∩U) := by
    by_cases hxD : x ∈ (D.carrier : Set (Space (m+1)))
    · exact ⟨D.carrier,D.carrier.isOpen,hxD,f,hf.mono subset_closure,
        fun _ _ => rfl⟩
    · have hxF : x ∈ frontier (D.carrier : Set (Space (m+1))) := by
        rw [D.carrier.isOpen.frontier_eq]
        exact ⟨hx,hxD⟩
      exact ⟨V,hV,hFrontierV hxF,g,hg.contDiffOn,hgf⟩
  obtain ⟨W,_,hKW,_,F,hF,hFc,hFO,hEq⟩ :=
    exists_compact_smooth_scalar_extension_of_local_germs
      (closure (D.carrier : Set (Space (m+1)))) O
      (closure (D.carrier : Set (Space (m+1)))) hK hO hClosureO f hLocal
  exact ⟨F,hF,hFc,hFO,fun x hx => hEq ⟨hx,hKW hx⟩⟩

end WeightedCalderon.InterfaceGluing
