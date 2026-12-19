module

public import PatchedInverseKernel
public import CompactBackgroundBounds

/-! A genuinely constructed symmetric jointly smooth off-diagonal
inverse kernel on the full boundary-joined regular domain, including
dimension two. The actual rectangle cover and both variable homogeneous
PDEs are proved; every point has a genuine local L2 inverse representation.
The final theorem derives all numerical/measurability bounds from the
actual smooth positive weight and continuous fixed background.
Only fixed-background closure continuity and smoothness on its regular
region remain explicit. This is not yet the diagonal Green point-source
law, local diagonal comparison or nonlinear C1 regularity theorem.
New global assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 theorem exists_boundaryJoined_offDiagonalKernel
    (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ)) :
    ∃ G : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal (boundaryJoinedRegular D.carrier a Γ)) ∧
      (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
        x ≠ y → G (x,y) = G (y,x)) ∧
      (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
        x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (x,w)) z) i) y) = 0) ∧
      (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
        x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (w,y)) z) i) x) = 0) ∧
      ∀ q ∈ regularOffDiagonal (boundaryJoinedRegular D.carrier a Γ),
        ∃ r : KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha (boundaryJoinedRegular D.carrier a Γ),
          q.1 ∈ r.V ∧ q.2 ∈ r.U ∧ EqOn G r.kernel (r.V ×ˢ r.U) := by
  let R := boundaryJoinedRegular D.carrier a Γ
  have cover (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) :
      ∃ r : KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha R,
        q.1 ∈ r.V ∧ q.2 ∈ r.U :=
    exists_kernel_rectangle_at D C hp hC γ a hγm hγnonneg hγC ha c N hc hN ham
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q.1 q.2 hq.1 hq.2.1 hq.2.2
  let G := patchedKernel D C hp hC γ a hγm hγnonneg hγC ha R cover
  refine ⟨G,patchedKernel_contDiffOn D C hp hC γ a hγm hγnonneg hγC ha R cover,
    (fun x hx y hy hne => patchedKernel_symmetric D C hp hC γ a hγm hγnonneg hγC ha R cover x y hx hy hne),
    (fun x hx y hy hne => patchedKernel_column_PDE D C hp hC γ a hγm hγnonneg hγC ha R cover x y hx hy hne),
    (fun x hx y hy hne => patchedKernel_row_PDE D C hp hC γ a hγm hγnonneg hγC ha R cover x y hx hy hne),?_⟩
  intro q hq
  obtain ⟨r,hx,hy⟩ := cover q hq
  exact ⟨r,hx,hy,patchedKernel_eq_on_rectangle D C hp hC γ a hγm hγnonneg hγC ha R cover r⟩

 theorem exists_offDiagonalKernel_of_continuous_background
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ)) :
    ∃ (C : ℝ) (hC : 0 ≤ C)
      (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
      (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
      (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
      (haLp : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)),
      ∃ G : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal (boundaryJoinedRegular D.carrier a Γ)) ∧
        (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
          x ≠ y → G (x,y) = G (y,x)) ∧
        (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
          x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
            (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (x,w)) z) i) y) = 0) ∧
        (∀ x ∈ boundaryJoinedRegular D.carrier a Γ, ∀ y ∈ boundaryJoinedRegular D.carrier a Γ,
          x ≠ y → (∑ i : Fin (m+1), PDE.partialDeriv i
            (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => G (w,y)) z) i) x) = 0) ∧
        ∀ q ∈ regularOffDiagonal (boundaryJoinedRegular D.carrier a Γ),
          ∃ r : KernelRectangle D C hp hC γ a hγm hγnonneg hγC haLp (boundaryJoinedRegular D.carrier a Γ),
            q.1 ∈ r.V ∧ q.2 ∈ r.U ∧ EqOn G r.kernel (r.V ×ˢ r.U) := by
  obtain ⟨c,hc,hclo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C,hC,hChi⟩ := hγ.bounded_on_closure D
  obtain ⟨N0,hN0⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn haCont
  let N := |N0|+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hγm := hγ.aestronglyMeasurable
  have ham := continuousOn_closure_gradient_aestronglyMeasurable D a haCont
  have haLp := continuousOn_closure_gradient_memLp D a haCont (ENNReal.ofReal p)
  have hlo (x) (hx : x ∈ D.carrier) : c ≤ γ x := hclo x (subset_closure hx)
  have hhi (x) (hx : x ∈ D.carrier) : γ x ≤ C :=
    (le_abs_self (γ x)).trans (hChi x (subset_closure hx))
  have hahi (x) (hx : x ∈ D.carrier) : ‖a x‖ ≤ N :=
    (hN0 x (subset_closure hx)).trans ((le_abs_self N0).trans (by dsimp [N]; linarith))
  have hnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (lt_of_lt_of_le hc (hlo x hx)).le
  have hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hhi x hx
  have hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ) := by
    obtain ⟨O,hΩO,hγO⟩ := hγ.1
    exact hγO.mono (fun x hx => hΩO (subset_closure
      (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).1))
  refine ⟨C,hC,hγm,hnonneg,hupper,haLp,?_⟩
  exact exists_boundaryJoined_offDiagonalKernel D c C N hp hc hC hN γ a hγm ham hnonneg hupper haLp
    hlo hhi hahi haCont Γ hΓ hΓne hγR haR

end WeightedCalderon.SuperquadraticSource
end
