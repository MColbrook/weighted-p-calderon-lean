module

public import KernelRectangles
public import TensorDivergenceGerm

/-! Pointwise patching of actual coherent two-sided inverse rectangles.
The generic cover below is output of exists_kernel_rectangle_at in the
source application. The global function is chosen from the constructed
rectangles and proved to agree with every rectangle, to be jointly
smooth off the diagonal, symmetric, and homogeneous in both variables.
Its local true-source representation is retained. The diagonal point
mass law, near-diagonal integrability and comparison are not asserted.
New gluing proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

 def regularOffDiagonal {n : ℕ} (R : Set (Space n)) : Set (Space n × Space n) :=
  {q | q.1 ∈ R ∧ q.2 ∈ R ∧ q.1 ≠ q.2}

 theorem regularOffDiagonal_isOpen {n : ℕ} (R : Set (Space n)) (hR : IsOpen R) :
    IsOpen (regularOffDiagonal R) := by
  have h := (hR.prod hR).inter (isOpen_ne_fun continuous_fst continuous_snd)
  have heq : regularOffDiagonal R = R ×ˢ R ∩ {q | q.1 ≠ q.2} := by
    ext q
    simp only [regularOffDiagonal,Set.mem_inter_iff,Set.mem_prod,Set.mem_setOf_eq,and_assoc]
  rw [heq]
  exact h

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (R : Set (Space (m+1)))

local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha R

 theorem KernelRectangle.product_subset_offDiagonal (r : Rect) :
    r.V ×ˢ r.U ⊆ regularOffDiagonal R := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨r.hVR (subset_closure hx),r.hUR (subset_closure hy),?_⟩
  intro heq
  exact Set.disjoint_left.mp (r.separated.mono subset_closure subset_closure) hy (heq ▸ hx)

variable (cover : ∀ q ∈ regularOffDiagonal R,
  ∃ r : KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha R, q.1 ∈ r.V ∧ q.2 ∈ r.U)

 def rectangleAt (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) : Rect :=
  (cover q hq).choose

local notation "At" => rectangleAt D C hp hC γ a hγm hγnonneg hγC ha R cover

 theorem rectangleAt_spec (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) :
    q.1 ∈ (At q hq).V ∧ q.2 ∈ (At q hq).U := (cover q hq).choose_spec

 def patchedKernel (q : Space (m+1) × Space (m+1)) : ℝ := by
  classical
  exact if hq : q ∈ regularOffDiagonal R then (At q hq).kernel q else 0

local notation "G" => patchedKernel D C hp hC γ a hγm hγnonneg hγC ha R cover

 theorem patchedKernel_eq_on_rectangle (r : Rect) : EqOn G r.kernel (r.V ×ˢ r.U) := by
  intro q hq
  have hoff := KernelRectangle.product_subset_offDiagonal D C hp hC γ a hγm hγnonneg hγC ha R r hq
  have hs := rectangleAt_spec D C hp hC γ a hγm hγnonneg hγC ha R cover q hoff
  unfold patchedKernel
  rw [dite_eq_left hoff]
  exact KernelRectangle.agree D C hp hC γ a hγm hγnonneg hγC ha
    (At q hoff) r ⟨⟨hs.1,hq.1⟩,⟨hs.2,hq.2⟩⟩

 theorem patchedKernel_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal R) := by
  intro q hq
  let r := At q hq
  have hs := rectangleAt_spec D C hp hC γ a hγm hγnonneg hγC ha R cover q hq
  have hN : r.V ×ˢ r.U ∈ 𝓝 q := (r.hV.prod r.hU).mem_nhds hs
  have heq : G =ᶠ[𝓝 q] r.kernel := eventually_of_mem hN
    (patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r)
  exact ((r.smooth.contDiffAt hN).congr_of_eventuallyEq heq).contDiffWithinAt

 theorem patchedKernel_symmetric (x y : Space (m+1)) (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    G (x,y) = G (y,x) := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := rectangleAt_spec D C hp hC γ a hγm hγnonneg hγC ha R cover (x,y) ⟨hx,hy,hne⟩
  have hleft := patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r hs
  have hsflip : (y,x) ∈ (KernelRectangle.flip D C hp hC γ a hγm hγnonneg hγC ha r).V ×ˢ
      (KernelRectangle.flip D C hp hC γ a hγm hγnonneg hγC ha r).U := by
    change y ∈ r.U ∧ x ∈ r.V
    exact ⟨hs.2,hs.1⟩
  have hright := patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover
    (KernelRectangle.flip D C hp hC γ a hγm hγnonneg hγC ha r) hsflip
  change G (y,x) = r.kernel (x,y) at hright
  exact hleft.trans hright.symm

 theorem patchedKernel_column_PDE (x y : Space (m+1))
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (x,w)) z) i) y) = 0 := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := rectangleAt_spec D C hp hC γ a hγm hγnonneg hγC ha R cover (x,y) ⟨hx,hy,hne⟩
  have heq : (fun w => G (x,w)) =ᶠ[𝓝 y] fun w => r.kernel (x,w) := by
    filter_upwards [r.hU.mem_nhds hs.2] with z hz
    exact patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r ⟨hs.1,hz⟩
  exact (LinearizedLocal.linearizedDivergence_congr_germ p γ a
    (fun w => G (x,w)) (fun w => r.kernel (x,w)) y heq).trans (r.columnPDE x hs.1 y hs.2)

 theorem patchedKernel_row_PDE (x y : Space (m+1))
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    (∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (w,y)) z) i) x) = 0 := by
  let r := At (x,y) ⟨hx,hy,hne⟩
  have hs := rectangleAt_spec D C hp hC γ a hγm hγnonneg hγC ha R cover (x,y) ⟨hx,hy,hne⟩
  have heq : (fun w => G (w,y)) =ᶠ[𝓝 x] fun w => r.kernel (w,y) := by
    filter_upwards [r.hV.mem_nhds hs.1] with z hz
    exact patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r ⟨hz,hs.2⟩
  exact (LinearizedLocal.linearizedDivergence_congr_germ p γ a
    (fun w => G (w,y)) (fun w => r.kernel (w,y)) x heq).trans (r.rowPDE y hs.2 x hs.1)

 theorem patchedKernel_source_representation (r : Rect) (F : DerivLp (m+1) 2 r.U) :
    ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f r.V ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) r.V]
        (wkpBaseCoordinateCLM (r.J (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha r.U r.I
          (sourceExtension D.carrier r.U r.hU.measurableSet F))) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => G (x,y) * F y) (SobolevSpace.domainMeasure (m+1) r.U) ∧
        (∫ y, G (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) r.U) = f x := by
  obtain ⟨f,hf,hrep,hread⟩ := r.sourceRepresentation F
  refine ⟨f,hf,hrep,fun x hx => ?_⟩
  have heq : (fun y => G (x,y) * F y) =ᵐ[SobolevSpace.domainMeasure (m+1) r.U]
      fun y => r.kernel (x,y) * F y := by
    filter_upwards [ae_restrict_mem r.hU.measurableSet] with y hy
    rw [patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r ⟨hx,hy⟩]
  exact ⟨(hread x hx).1.congr heq.symm,(integral_congr_ae heq).trans (hread x hx).2⟩

end WeightedCalderon.SuperquadraticSource
end
