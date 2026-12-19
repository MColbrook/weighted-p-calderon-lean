module
public import BoundaryFaceRetraction
public import SupportedSmoothExtension
public import CollarConormalKernelField

/-! ONE ambient smooth extension of a boundary kernel on actual smooth
physical chart patches. The actual face retractions take an open
neighborhood to the physical frontier. Composing a jointly within-closure
smooth field with them therefore gives one jointly smooth ambient field,
identical on the true boundary. Compact real cutoffs yield a genuine
global compact smooth extension, with no finite-order choice or boundary
continuity certificate. The construction applies to the actual mixed
conormal field; DN identification remains a separate variational step.
New proof assembly: Codex AI. Attributed real
chart geometry, locality and smooth within-closure kernels reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

 def actualBoundaryKernelRetraction
    (e f : OpenPartialHomeomorph (Space n) (Space n)) (i j : Fin n)
    (K : Space n × Space n → ℝ) (z : Space n × Space n) : ℝ :=
  K (actualBoundaryFaceRetraction e i z.1,actualBoundaryFaceRetraction f j z.2)

 theorem actualBoundaryKernelRetraction_contDiffOn
    (Ω : Set (Space n))
    (e f : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (i j : Fin n)
    (heside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i)
    (hfside : ∀ x ∈ f.source,x ∈ Ω ↔ 0 < f x j)
    (K : Space n × Space n → ℝ)
    (hK : ContDiffOn ℝ ∞ K ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source))) :
    ContDiffOn ℝ ∞ (actualBoundaryKernelRetraction e f i j K)
      (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j) := by
  have hR : ContDiff ℝ ∞ (fun z : Space n × Space n =>
      (actualBoundaryFaceRetraction e i z.1,actualBoundaryFaceRetraction f j z.2)) :=
    ((actualBoundaryFaceRetraction_contDiff e he hei i).comp contDiff_fst).prodMk
      ((actualBoundaryFaceRetraction_contDiff f hf hfi j).comp contDiff_snd)
  apply hK.comp hR.contDiffOn
  intro z hz
  have hx := actualBoundaryFaceRetraction_mapsTo Ω e i heside hz.1
  have hy := actualBoundaryFaceRetraction_mapsTo Ω f j hfside hz.2
  exact ⟨⟨frontier_subset_closure hx.1,hx.2⟩,⟨frontier_subset_closure hy.1,hy.2⟩⟩

 theorem actualBoundaryKernelRetraction_eq_on_frontier
    (Ω : Set (Space n))
    (e f : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hf : ContDiff ℝ ∞ f)
    (i j : Fin n)
    (heside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i)
    (hfside : ∀ x ∈ f.source,x ∈ Ω ↔ 0 < f x j)
    (K : Space n × Space n → ℝ) :
    EqOn (actualBoundaryKernelRetraction e f i j K) K
      ((frontier Ω ∩ e.source) ×ˢ (frontier Ω ∩ f.source)) := by
  intro z hz
  unfold actualBoundaryKernelRetraction
  rw [actualBoundaryFaceRetraction_eq_id_on_frontier Ω e he i heside hz.1,
    actualBoundaryFaceRetraction_eq_id_on_frontier Ω f hf j hfside hz.2]
  rfl

 theorem actualBoundaryKernel_exists_compact_smooth_extension
    (Ω : Set (Space n))
    (e f : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (i j : Fin n)
    (heside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i)
    (hfside : ∀ x ∈ f.source,x ∈ Ω ↔ 0 < f x j)
    (K : Space n × Space n → ℝ)
    (hK : ContDiffOn ℝ ∞ K ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source)))
    (χ ρ : 𝓓((⊤ : Opens (Space n)),ℝ))
    (hχ : tsupport χ.toFun ⊆ actualBoundaryFaceWindow e i)
    (hρ : tsupport ρ.toFun ⊆ actualBoundaryFaceWindow f j) :
    ∃ H : Space n × Space n → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ x ∈ frontier Ω ∩ e.source,∀ y ∈ frontier Ω ∩ f.source,
        H (x,y)=χ x*ρ y*K (x,y) := by
  let H : Space n × Space n → ℝ := fun z =>
    χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z
  have hU : IsOpen (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j) :=
    (actualBoundaryFaceWindow_isOpen e he i).prod (actualBoundaryFaceWindow_isOpen f hf j)
  have hHs : ContDiffOn ℝ ∞ H
      (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j) :=
    ((χ.contDiff.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd)).contDiffOn.mul
      (actualBoundaryKernelRetraction_contDiffOn Ω e f he hei hf hfi i j heside hfside K hK)
  have hzero : ∀ z ∉ (tsupport χ.toFun ×ˢ tsupport ρ.toFun),H z=0 := by
    intro z hz
    by_cases hx : z.1 ∈ tsupport χ.toFun
    · have hy : z.2 ∉ tsupport ρ.toFun := fun hy => hz ⟨hx,hy⟩
      have hy0 : ρ z.2=0 := image_eq_zero_of_notMem_tsupport hy
      change χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z=0
      rw [hy0,mul_zero,zero_mul]
    · have hx0 : χ z.1=0 := image_eq_zero_of_notMem_tsupport hx
      change χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z=0
      rw [hx0,zero_mul,zero_mul]
  have hsm := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j)
    (tsupport χ.toFun ×ˢ tsupport ρ.toFun) hU
    (χ.hasCompactSupport.prod ρ.hasCompactSupport)
    (fun z hz => ⟨hχ hz.1,hρ hz.2⟩) H hHs hzero
  refine ⟨H,hsm.1,hsm.2,?_⟩
  intro x hx y hy
  have heq : actualBoundaryKernelRetraction e f i j K (x,y)=K (x,y) :=
    actualBoundaryKernelRetraction_eq_on_frontier Ω e f he hf i j heside hfside K
      (show (x,y) ∈ (frontier Ω ∩ e.source) ×ˢ (frontier Ω ∩ f.source) from ⟨hx,hy⟩)
  exact congrArg (fun v : ℝ => χ x*ρ y*v) heq

end WeightedCalderon.GreenSource
