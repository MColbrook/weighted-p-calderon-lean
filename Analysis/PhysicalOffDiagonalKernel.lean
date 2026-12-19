module

public import PhysicalPatchedKernel

/-! From a genuine physical Sobolev inverse to a symmetric jointly
smooth off-diagonal kernel on an actual open regular region. The cover
is constructed from noncritical neighborhoods and the literal source
equation; no kernel regularity certificate is an input.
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
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}

 theorem exists_physical_offDiagonalKernel
    (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space (m+1))))
    (c C N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hlo : ∀ z ∈ R, c ≤ γ z) (hhi : ∀ z ∈ R, γ z ≤ C)
    (hane : ∀ z ∈ R, a z ≠ 0) (hahi : ∀ z ∈ R, ‖a z‖ ≤ N)
    (hsource : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space (m+1) → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (hsym : ∀ F G : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      ⟪wkpBaseCoordinateCLM (S F),G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G)⟫_ℝ) :
    ∃ G : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal R) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → G (x,y) = G (y,x)) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (x,w)) z) i) y) = 0) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (w,y)) z) i) x) = 0) ∧
      ∀ q ∈ regularOffDiagonal R, ∃ r : PhysicalKernelRectangle Ω p γ a S R,
        q.1 ∈ r.V ∧ q.2 ∈ r.U ∧ EqOn G r.kernel (r.V ×ˢ r.U) := by
  have cover (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) :
      ∃ r : PhysicalKernelRectangle Ω p γ a S R, q.1 ∈ r.V ∧ q.2 ∈ r.U :=
    exists_physical_kernel_rectangle_at Ω p γ a S R hR hRΩ c C N hp hc hC hN
      hγ ha hlo hhi hane hahi hsource hsym q.1 q.2 hq.1 hq.2.1 hq.2.2
  let G := physicalPatchedKernel Ω p γ a S R cover
  refine ⟨G,physicalPatchedKernel_contDiffOn Ω p γ a S R cover,
    (fun x hx y hy hne => physicalPatchedKernel_symmetric Ω p γ a S R cover x y hx hy hne),
    (fun x hx y hy hne => physicalPatchedKernel_column_PDE Ω p γ a S R cover x y hx hy hne),
    (fun x hx y hy hne => physicalPatchedKernel_row_PDE Ω p γ a S R cover x y hx hy hne),?_⟩
  intro q hq
  obtain ⟨r,hx,hy⟩ := cover q hq
  exact ⟨r,hx,hy,physicalPatchedKernel_eq_on_rectangle Ω p γ a S R cover r⟩

end WeightedCalderon.GreenSource
end
