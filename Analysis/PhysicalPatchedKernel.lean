module

public import PhysicalKernelRectangles
public import PatchedInverseKernel

/-! Actual global patching of coherent physical source-kernel rectangles.
The generic cover is derived from the genuine source equation in the
next raw-data application. Joint off-diagonal smoothness, symmetry,
both homogeneous equations and actual local source representations
are proved. No diagonal integrability or point-source law is inferred.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal regularOffDiagonal_isOpen)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (R : Set (Space (m+1)))
local notation "Rect" => PhysicalKernelRectangle Ω p γ a S R

 theorem PhysicalKernelRectangle.product_subset_offDiagonal (r : Rect) :
    r.V ×ˢ r.U ⊆ regularOffDiagonal R := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨r.hVR (subset_closure hx),r.hUR (subset_closure hy),?_⟩
  intro heq
  exact Set.disjoint_left.mp (r.separated.mono subset_closure subset_closure) hy (heq ▸ hx)

variable (cover : ∀ q ∈ regularOffDiagonal R,
  ∃ r : PhysicalKernelRectangle Ω p γ a S R, q.1 ∈ r.V ∧ q.2 ∈ r.U)

 def physicalRectangleAt (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) : Rect :=
  (cover q hq).choose

local notation "At" => physicalRectangleAt Ω p γ a S R cover

 theorem physicalRectangleAt_spec (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) :
    q.1 ∈ (At q hq).V ∧ q.2 ∈ (At q hq).U := (cover q hq).choose_spec

 def physicalPatchedKernel (q : Space (m+1) × Space (m+1)) : ℝ := by
  classical
  exact if hq : q ∈ regularOffDiagonal R then (At q hq).kernel q else 0

local notation "G" => physicalPatchedKernel Ω p γ a S R cover

 theorem physicalPatchedKernel_eq_on_rectangle (r : Rect) : EqOn G r.kernel (r.V ×ˢ r.U) := by
  intro q hq
  have hoff := PhysicalKernelRectangle.product_subset_offDiagonal Ω p γ a S R r hq
  have hs := physicalRectangleAt_spec Ω p γ a S R cover q hoff
  unfold physicalPatchedKernel
  rw [dite_eq_left hoff]
  exact PhysicalKernelRectangle.agree Ω p γ a S
    (At q hoff) r ⟨⟨hs.1,hq.1⟩,⟨hs.2,hq.2⟩⟩

 theorem physicalPatchedKernel_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal R) := by
  intro q hq
  let r := At q hq
  have hs := physicalRectangleAt_spec Ω p γ a S R cover q hq
  have hN : r.V ×ˢ r.U ∈ 𝓝 q := (r.hV.prod r.hU).mem_nhds hs
  have heq : G =ᶠ[𝓝 q] r.kernel := eventually_of_mem hN
    (physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r)
  exact ((r.smooth.contDiffAt hN).congr_of_eventuallyEq heq).contDiffWithinAt

 theorem physicalPatchedKernel_symmetric (x y : Space (m+1)) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    G (x,y) = G (y,x) := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := physicalRectangleAt_spec Ω p γ a S R cover (x,y) ⟨hx,hy,hne⟩
  have hleft := physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r hs
  have hsflip : (y,x) ∈ (PhysicalKernelRectangle.flip Ω p γ a S r).V ×ˢ
      (PhysicalKernelRectangle.flip Ω p γ a S r).U := by
    change y ∈ r.U ∧ x ∈ r.V
    exact ⟨hs.2,hs.1⟩
  have hright := physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover
    (PhysicalKernelRectangle.flip Ω p γ a S r) hsflip
  change G (y,x) = r.kernel (x,y) at hright
  exact hleft.trans hright.symm

 theorem physicalPatchedKernel_column_PDE (x y : Space (m+1))
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (x,w)) z) i) y) = 0 := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := physicalRectangleAt_spec Ω p γ a S R cover (x,y) ⟨hx,hy,hne⟩
  have heq : (fun w => G (x,w)) =ᶠ[𝓝 y] fun w => r.kernel (x,w) := by
    filter_upwards [r.hU.mem_nhds hs.2] with z hz
    exact physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r ⟨hs.1,hz⟩
  exact (LinearizedLocal.linearizedDivergence_congr_germ p γ a
    (fun w => G (x,w)) (fun w => r.kernel (x,w)) y heq).trans (r.columnPDE x hs.1 y hs.2)

 theorem physicalPatchedKernel_row_PDE (x y : Space (m+1))
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (w,y)) z) i) x) = 0 := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := physicalRectangleAt_spec Ω p γ a S R cover (x,y) ⟨hx,hy,hne⟩
  have heq : (fun w => G (w,y)) =ᶠ[𝓝 x] fun w => r.kernel (w,y) := by
    filter_upwards [r.hV.mem_nhds hs.1] with z hz
    exact physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r ⟨hz,hs.2⟩
  exact (LinearizedLocal.linearizedDivergence_congr_germ p γ a
    (fun w => G (w,y)) (fun w => r.kernel (w,y)) x heq).trans (r.rowPDE y hs.2 x hs.1)

 theorem physicalPatchedKernel_source_representation (r : Rect) (F : DerivLp (m+1) 2 r.U) :
    ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f r.V ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) r.V]
        (wkpBaseCoordinateCLM (restrictCLM r.hV.measurableSet r.hVΩ
          (S (sourceExtension Ω r.U r.hU.measurableSet F))) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => G (x,y) * F y) (SobolevSpace.domainMeasure (m+1) r.U) ∧
        (∫ y, G (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) r.U) = f x := by
  obtain ⟨f,hf,hrep,hread⟩ := r.sourceRepresentation F
  refine ⟨f,hf,hrep,fun x hx => ?_⟩
  have heq : (fun y => G (x,y) * F y) =ᵐ[SobolevSpace.domainMeasure (m+1) r.U]
      fun y => r.kernel (x,y) * F y := by
    filter_upwards [ae_restrict_mem r.hU.measurableSet] with y hy
    rw [physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r ⟨hx,hy⟩]
  exact ⟨(hread x hx).1.congr heq.symm,(integral_congr_ae heq).trans (hread x hx).2⟩

end WeightedCalderon.GreenSource
end
